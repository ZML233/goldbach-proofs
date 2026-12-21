import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeAlgebra
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Matrix

/- Constant graded basis change for the rank-six connection.
The coordinate matrices are obtained from the two residue chains in the
approved PrimeGap186Kloosterman2Correlation development, adapted from
FriedlanderIwaniec1985Tau3Ap58over115 (Apache-2.0). -/

open Dwork Dwork.Birch Matrix
namespace Kl3Mill

private def basisU17 : Matrix (Fin 6) (Fin 6) ℚ := !![1,0,0,0,0,0;
       0,3283/11880,0,-5081/25245,0,0;
       0,0,506111/4852980,0,-13681/2500020,0;
       0,-343/792,0,983/1683,0,0;
       0,0,-234673/3235320,0,25223/1666680,0;
       0,0,0,0,0,1/748]
private def basisV17 : Matrix (Fin 6) (Fin 6) ℚ := !![1,0,0,0,0,0;
       0,19660/2499,0,20324/7497,0,0;
       0,0,277453/21658,0,150491/32487,0;
       0,35/6,0,67/18,0,0;
       0,0,234673/3822,0,506111/5733,0;
       0,0,0,0,0,748]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem basis17_rat : basisU17 * basisV17 = 1 ∧ basisV17 * basisU17 = 1 ∧
    basisU17 * conn (17:ℚ) (16:ℚ) 0 0 * basisV17 = L6 ∧
    (∀ i j, wt6 i ≠ wt6 j → basisU17 i j = 0) ∧
    (∀ i j, wt6 i ≠ wt6 j → basisV17 i j = 0) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

private def basisU19 : Matrix (Fin 6) (Fin 6) ℚ := !![1,0,0,0,0,0;
       0,22/81,0,-35/171,0,0;
       0,0,22042/236763,0,-530/121581,0;
       0,-440/999,0,1213/2109,0,0;
       0,0,-5155/78921,0,488/40527,0;
       0,0,0,0,0,2/2109]
private def basisV19 : Matrix (Fin 6) (Fin 6) ℚ := !![1,0,0,0,0,0;
       0,3639/418,0,1295/418,0,0;
       0,0,9028/627,0,9805/1881,0;
       0,20/3,0,37/9,0,0;
       0,0,5155/66,0,11021/99,0;
       0,0,0,0,0,2109/2]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem basis19_rat : basisU19 * basisV19 = 1 ∧ basisV19 * basisU19 = 1 ∧
    basisU19 * conn (19:ℚ) (18:ℚ) 0 0 * basisV19 = L6 ∧
    (∀ i j, wt6 i ≠ wt6 j → basisU19 i j = 0) ∧
    (∀ i j, wt6 i ≠ wt6 j → basisV19 i j = 0) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

private lemma map_L6 {K : Type*} [Field K] [CharZero K] :
    (L6 (R := ℚ)).map (Rat.castHom K) = L6 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [L6, G6, map_ofNat]

private theorem basis_transport {K : Type*} [Field K] [CharZero K] (r s : ℕ)
    (U V : Matrix (Fin 6) (Fin 6) ℚ)
    (hUV : U*V = 1) (hVU : V*U = 1)
    (h : U * conn (r:ℚ) (s:ℚ) 0 0 * V = L6)
    (hU : ∀ i j, wt6 i ≠ wt6 j → U i j = 0)
    (hV : ∀ i j, wt6 i ≠ wt6 j → V i j = 0) :
    ∃ U V : Matrix (Fin 6) (Fin 6) K, U*V = 1 ∧ V*U = 1 ∧
      U * conn (r:K) (s:K) 0 0 * V = L6 ∧
      (∀ i j, wt6 i ≠ wt6 j → U i j = 0) ∧ (∀ i j, wt6 i ≠ wt6 j → V i j = 0) := by
  let f := Rat.castHom K
  refine ⟨U.map f,V.map f,?_,?_,?_,?_,?_⟩
  · rw [← Matrix.map_mul, hUV]
    ext i j; simp [Matrix.one_apply]
  · rw [← Matrix.map_mul, hVU]
    ext i j; simp [Matrix.one_apply]
  · have hf := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℚ => M.map f) h
    simpa only [Matrix.map_mul, map_conn, map_natCast, map_zero, f, map_L6] using hf
  · intro i j hij
    simp [hU i j hij]
  · intro i j hij
    simp [hV i j hij]

theorem path_basis {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (hrs : (r = 17 ∧ s = 16) ∨ (r = 19 ∧ s = 18)) :
    ∃ U V : Matrix (Fin 6) (Fin 6) K, U*V = 1 ∧ V*U = 1 ∧
      U * conn (r:K) (s:K) 0 0 * V = L6 ∧
      (∀ i j, wt6 i ≠ wt6 j → U i j = 0) ∧ (∀ i j, wt6 i ≠ wt6 j → V i j = 0) := by
  rcases hrs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨h1,h2,h3,h4,h5⟩ := basis17_rat
    exact basis_transport 17 16 basisU17 basisV17 h1 h2 h3 h4 h5
  · obtain ⟨h1,h2,h3,h4,h5⟩ := basis19_rat
    exact basis_transport 19 18 basisU19 basisV19 h1 h2 h3 h4 h5

end Kl3Mill
