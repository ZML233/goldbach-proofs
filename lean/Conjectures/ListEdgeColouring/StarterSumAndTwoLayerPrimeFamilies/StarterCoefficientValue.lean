import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterSignedCoefficient
import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterCofactorPf
import Mathlib.NumberTheory.Wilson
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.MvPolynomial.Coeff

open scoped BigOperators
open Finset MvPolynomial

namespace StarterSignedCoeff
noncomputable section
open Classical

theorem prod_index_factorial (m : ℕ) :
    (∏ i : Fin m,(i.val+1))=m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc,Nat.factorial_succ,← ih]
    simp [mul_comm]

theorem cofactor_linear_coeff {m : ℕ} [Fact (m*2+1).Prime] :
    ((StarterCofactor.cofactorLinear (m:=m))^m).coeff target =
      (2:ZMod (m*2+1))^m*(m.factorial:ZMod (m*2+1))^2 := by
  let R := ZMod (m*2+1)
  let a (i : Fin m) : R := i.val+1
  let B : MvPolynomial (Fin m) R := ∑ i, a i • X i
  have eq : StarterCofactor.cofactorLinear (m:=m) = C (2:R)*B := by
    unfold StarterCofactor.cofactorLinear StarterCofactor.firstMoment StarterCofactor.widthClass
    simp [B,a,smul_eq_C_mul,map_ofNat,Nat.cast_add]
  have td (i : Fin m) : target i=1 := rfl
  have ss : (target : Fin m→₀ℕ).sum (fun _ x => x)=m := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [td]
  have tμ : (target : Fin m→₀ℕ).multinomial=m.factorial := by
    rw [Finsupp.multinomial_eq_of_support_subset (subset_univ _)]
    have h := Nat.multinomial_spec (s:=(univ : Finset (Fin m))) (f:=(target : Fin m→₀ℕ))
    simpa [td] using h
  have hw : (∏ i : Fin m,a i) = (m.factorial:R) := by
    simpa [a,Nat.cast_add,Nat.cast_prod] using congrArg (fun n : ℕ => (n:R)) (prod_index_factorial m)
  rw [eq,mul_pow,←map_pow,coeff_C_mul]
  unfold B
  rw [coeff_linearCombination_X_pow_of_fintype,if_pos ss,tμ,Finsupp.prod_fintype _ _ (by simp)]
  simp_rw [td,pow_one]
  rw [hw,pow_two]

theorem half_factorial_sq {m : ℕ} [Fact (m*2+1).Prime] :
    (m.factorial:ZMod (m*2+1))^2=(-1:ZMod (m*2+1))^(m+1) := by
  have h := ZMod.factorial_eq_neg_one_pow_mul_half_factorial_sq
      (p:=m*2+1) (show Odd (m*2+1) from ⟨m,by omega⟩)
  rw [ZMod.wilsons_lemma,show (m*2+1-1)/2=m by omega] at h
  have hs : (-1:ZMod (m*2+1))^m * (-1)^m=1 := by
    rw [← pow_add,← two_mul,pow_mul]
    simp
  calc
    _ = ((-1)^m*(-1)^m : ZMod (m*2+1))*(m.factorial:ZMod (m*2+1))^2 := by rw [hs,one_mul]
    _ = (-1)^m*(-1) := by rw [mul_assoc,← h]
    _ = _ := by rw [pow_succ]

theorem legendre_triangle (m : ℕ) [Fact (m*2+1).Prime] :
    (legendreSym (m*2+1) 2 : ZMod (m*2+1)) = (-1)^(m*(m-1)/2+m) := by
  let r := m % 4
  let q := m/4
  have hmq : m=r+4*q := by
    have := Nat.mod_add_div m 4
    omega
  have hr : r<4 := Nat.mod_lt _ (by decide)
  have hp : (m*2+1) % 8=2*r+1 := by omega
  have hh : m*(m+1)/2 = m*(m-1)/2+m := by
    by_cases hz : m=0
    · simp [hz]
    · have he : m*(m+1) = m*(m-1)+m*2 := by
        have ea : m+1=(m-1)+2 := by omega
        rw [ea,mul_add]
      rw [he]
      omega
  have eqn : m*(m+1) = r*(r+1)+(2*q*(4*q+2*r+1))*2 := by
    nth_rw 1 [hmq]
    rw [show m+1=(r+4*q)+1 by omega]
    ring
  let v := q*(4*q+2*r+1)
  have heq : m*(m+1)=r*(r+1)+v*4 := by rw [eqn]; dsimp [v]; ring
  have htri : (m*(m+1)/2) % 2=(r*(r+1)/2) % 2 := by rw [heq]; omega
  rw [← hh,neg_one_pow_eq_pow_mod_two,htri,legendreSym.at_two (by omega : m*2+1≠2),
    ZMod.χ₈_nat_eq_if_mod_eight,hp,if_neg (by omega : ¬ (m*2+1) % 2=0)]
  rcases (by omega : r=0 ∨ r=1 ∨ r=2 ∨ r=3) with h|h|h|h <;> simp [h]

theorem signed_starter_value_odd_form (m : ℕ) [Fact (m*2+1).Prime] :
    (StarterResearch.signedStarterCount (m*2+1) : ZMod (m*2+1)) =
      - (legendreSym (m*2+1) 2 : ZMod (m*2+1)) := by
  let R := ZMod (m*2+1)
  let s : R := (-1:R)^(m*(m-1)/2)
  let l : R := (legendreSym (m*2+1) 2 : R)
  let T : R := (StarterResearch.signedStarterCount (m*2+1):R)
  have h := signed_starter_as_coeff (m:=m)
  rw [StarterCofactor.expansion_edgeWeight_legendre,coeff_C_mul,cofactor_linear_coeff,
    ← StarterCofactor.legendre_two,half_factorial_sq] at h
  change l*(l*((-1:R)^(m+1)))=s*T at h
  have hsq : l*l=1 := by
    have g := legendreSym.sq_one (p:=m*2+1) (a:=2) (by
      intro hz
      have he : ((2:ℕ):ZMod (m*2+1))=0 := hz
      rw [ZMod.natCast_eq_zero_iff] at he
      exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by
        have h := (Fact.out : (m*2+1).Prime).two_le
        omega)) he)
    change ((legendreSym (m*2+1) 2 : ℤ):R)*((legendreSym (m*2+1) 2 : ℤ):R)=1
    rw [← pow_two,← Int.cast_pow,g,Int.cast_one]
  rw [← mul_assoc,hsq,one_mul] at h
  have hs : s*s=1 := by
    dsimp [s]
    rw [← pow_add,← two_mul,pow_mul]
    simp
  have eq : -l=s*((-1:R)^(m+1)) := by
    change -((legendreSym (m*2+1) 2 : ℤ):R) = (-1:R)^(m*(m-1)/2)*(-1)^(m+1)
    rw [legendre_triangle,←pow_add,←Nat.add_assoc,pow_succ]
    ring
  change T = -l
  rw [eq,h,← mul_assoc,hs,one_mul]

theorem signed_starter_value (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (StarterResearch.signedStarterCount p:ZMod p) = -(legendreSym p 2:ZMod p) := by
  obtain ⟨m,hm⟩ := hp
  have h : p=m*2+1 := by omega
  clear hm
  subst p
  exact signed_starter_value_odd_form m

end
end StarterSignedCoeff
