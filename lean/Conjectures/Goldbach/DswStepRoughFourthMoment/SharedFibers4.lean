import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedElementary

section
-- SharedFibers4
open Polynomial
namespace Score4DSW


theorem reduced_diag {K : Type*} [Field K] (A B t u : K[X]) (hA : A.Monic) (hB : B.Monic)
   (he : A.natDegree = B.natDegree) (ht : IsCoprime A t) (hc : t*B = u*A) : A=B ∧ t=u := by
  have hv : A ∣ t*B := hc ▸ dvd_mul_left A u
  have hab := Polynomial.eq_of_dvd_of_natDegree_le_of_leadingCoeff (ht.dvd_of_dvd_mul_left hv) he.ge (hA.leadingCoeff.trans hB.leadingCoeff.symm)
  subst B
  exact ⟨rfl, mul_right_cancel₀ hA.ne_zero hc⟩


theorem fiber_cap (q b H j : ℕ) (hb : b < H) :
  q^(H-b)*(q^(H+b-j)-1) ≤ q^(2*H-j) := by
  by_cases hj : H+b ≤ j
  · rw [Nat.sub_eq_zero_of_le hj]; simp
  · calc q^(H-b)*(q^(H+b-j)-1) ≤ q^(H-b)*q^(H+b-j) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
         _ = q^(2*H-j) := by rw [← pow_add]; congr 1; omega


theorem nonzero_fiber_bound (K : Type) [Field K] [Fintype K] (b H j : ℕ) (U V : K[X])
  (hb : b < H) (hU : U.Monic) (hV : V.Monic) (du : U.natDegree=b) (dv : V.natDegree=b)
  (hc : IsCoprime U V) :
  let W := fun (k : ℕ) (P : K[X]) => P=0 ∨ P.natDegree < k
  let S := {p : K[X] × K[X] | W H p.1 ∧ W H p.2 ∧ p.1*V-p.2*U≠0 ∧ W (H+b-j) (p.1*V-p.2*U)}
  S.Finite ∧ S.ncard ≤ (Fintype.card K)^(2*H-j) := by
  intro W S
  obtain ⟨hf, he⟩ := Score4Replay.shared_fiber_count K b H j U V hb hU hV du dv hc
  exact ⟨hf, he.le.trans (fiber_cap _ _ _ _ hb)⟩
end Score4DSW
end
