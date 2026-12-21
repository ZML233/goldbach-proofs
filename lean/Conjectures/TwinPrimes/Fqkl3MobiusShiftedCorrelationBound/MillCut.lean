import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillAPI
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixConnection
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.DirectFrob

/- Generalization of PrimeGap186Kloosterman2Correlation.SixConnection to
   arbitrary exponents and q-Frobenius. Based on gfhdhytghd and Google
   DeepMind formal-papers, Apache-2.0. -/
open Dwork Dwork.Birch Dwork.Birch.Split
noncomputable section
namespace Kl3Mill.Cut
variable {R : Type*} [CommRing R] (r s : ℕ)

private theorem pair_twist (x y : R) :
    J9 x y * (((r:R)*x) • E1 + ((s:R)*y) • E2) =
      ((r:R)*x) • E1 + ((s:R)*y) • E2 - (((r:R)+s)*x*y) • (E1 * E2) := by
  have he : (E1 : Matrix I9 I9 R) * E2 * E1 = 0 := by
    rw [E1_mul_E2, mul_assoc, E1_mul_E1, mul_zero]
  have h : (E1 : Matrix I9 I9 R) * E2 * E2 = 0 := by
    rw [mul_assoc, E2_mul_E2, mul_zero]
  simp only [J9, add_mul, sub_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm,
    he, h, E1_mul_E1, E2_mul_E2, smul_zero]
  simp only [E1_mul_E2]
  module

variable {κ : Type*}

private theorem N1_mul (M : Matrix I9 κ R) (i : I9) (j : κ) :
    ((N1 : Matrix I9 I9 R) * M) i j = ![0, M (0,i.2) j, M (1,i.2) j] i.1 := by
  rcases i with ⟨a,b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, N1, Matrix.kroneckerMap_apply, Matrix.one_apply]
  fin_cases a <;> simp [Fin.sum_univ_three, nil3]

private theorem N2_mul (M : Matrix I9 κ R) (i : I9) (j : κ) :
    ((N2 : Matrix I9 I9 R) * M) i j = ![0, M (i.1,0) j, M (i.1,1) j] i.2 := by
  rcases i with ⟨a,b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp [N2, Matrix.kroneckerMap_apply, Matrix.one_apply]
  fin_cases b <;> simp [Fin.sum_univ_three, nil3]

private theorem E1_mul (M : Matrix I9 κ R) (i : I9) (j : κ) :
    ((E1 : Matrix I9 I9 R) * M) i j = ![M (2,i.2) j, 0, 0] i.1 := by
  rcases i with ⟨a,b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, E1, Matrix.kroneckerMap_apply, Matrix.one_apply]
  fin_cases a <;> simp [Fin.sum_univ_three, top3]

private theorem E2_mul (M : Matrix I9 κ R) (i : I9) (j : κ) :
    ((E2 : Matrix I9 I9 R) * M) i j = ![M (i.1,2) j, 0, 0] i.2 := by
  rcases i with ⟨a,b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp [E2, Matrix.kroneckerMap_apply, Matrix.one_apply]
  fin_cases b <;> simp [Fin.sum_univ_three, top3]

set_option maxHeartbeats 6000000 in
theorem connection_inc (x y : R) : gNine r s x y * inc = inc * conn (r:R) (s:R) x y := by
  rw [gNine, pair_twist, N9]
  simp only [Matrix.mul_assoc, Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul]
  apply Matrix.ext
  rintro ⟨a,b⟩ j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    N1_mul, N2_mul, E1_mul, E2_mul]
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    simp [inc, conn, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma connection_map {S : Type*} [CommRing S] (f : R →+* S) (x y : R) :
    (gNine r s x y).map f * inc = inc * (conn (r:R) (s:R) x y).map f := by
  have h := congrArg (fun M => M.map f) (connection_inc r s x y)
  simpa only [Matrix.map_mul, inc_map] using h


variable {p : ℕ} [Fact p.Prime] {S : PosReal}
lemma ode_cut6 (hS : 1 < S.1) (q : ℕ) (hq : 2 ≤ q)
    (x y : TateDisk p (S.pow q)) (M : Matrix I9 I9 (TateDisk p S))
    (hm : quotient * M * inc = (0 : Matrix (Fin 3) (Fin 6) (TateDisk p S)))
    (h : ∀ i j, TateDisk.D (M i j) +
        (q : ℂ_[p]) • ∑ l, TateDisk.frob q (by omega) (gNine r s x y i l) * M l j =
      ∑ l, M i l * TateDisk.restrict (PosReal.le_pow hS.le (by omega))
        (gNine r s x y l j)) (i j : Fin 6) :
    TateDisk.D (cut6 M i j) +
        (q : ℂ_[p]) • ∑ l, TateDisk.frob q (by omega) (conn (r : TateDisk p (S.pow q)) s x y i l) * cut6 M l j =
      ∑ l, cut6 M i l * TateDisk.restrict (PosReal.le_pow hS.le (by omega))
        (conn (r : TateDisk p (S.pow q)) s x y l j) := by
  let f : TateDisk p (S.pow q) →+* TateDisk p S :=
    (TateDisk.frob q (by omega)).toRingHom
  let g : TateDisk p (S.pow q) →+* TateDisk p S :=
    (TateDisk.restrict (PosReal.le_pow hS.le (by omega))).toRingHom
  have hmat : M.map TateDisk.D + (q : ℂ_[p]) • ((gNine r s x y).map f * M) =
      M * (gNine r s x y).map g := Matrix.ext fun i j => h i j
  have h' := congrArg cut6 hmat
  have hplus (A B : Matrix I9 I9 (TateDisk p S)) :
      cut6 (A + (q : ℂ_[p]) • B) = cut6 A + (q : ℂ_[p]) • cut6 B := by
    simp only [cut6, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hplus, ← D_cut6, cut6_mul hm, cut6_of_intertwine (connection_map r s f x y),
    cut6_mul (show quotient * (gNine r s x y).map g * inc = 0 by
      rw [Matrix.mul_assoc, connection_map, ← Matrix.mul_assoc, quotient_inc, Matrix.zero_mul]),
    cut6_of_intertwine (connection_map r s g x y)] at h'
  exact congrFun (congrFun h' i) j

end Kl3Mill.Cut
end
