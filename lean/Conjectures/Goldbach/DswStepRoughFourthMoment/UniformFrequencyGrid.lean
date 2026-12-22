import Mathlib.RingTheory.RootsOfUnity.Complex
import Conjectures.Goldbach.DswStepRoughFourthMoment.TrueRowEuler

section
-- UniformFrequencyGrid
open Finset Polynomial Score5Weighted
namespace Score5Grid
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]



theorem common_grid {ι:Type} (s:Finset ι) (D:ι→K[X]) (B i h:ℕ) (hi:i≤B) :
    ∃ (N:ℕ) (z:ℂ), 0<N ∧ IsPrimitiveRoot z N ∧ ‖z‖=1 ∧
    ∀ x∈s, D x≠0 →
    (∑ v∈range N,∑ w∈range N,((cutP (D x) B).eval (z^v)*((z^i)⁻¹)^v)*
        ((signedP (D x)).eval (z^w)*((z^h)⁻¹)^w)) /
        ((N:ℂ)^2*(Fintype.card K:ℂ)^(i+h)) =
      Score5DSW.renorm (D x) i * Score5DSW.undo (D x) h := by
  classical
  let N := s.sup (fun x=>max (cutP (D x) B).natDegree (signedP (D x)).natDegree) + i + h + 1
  let z := Complex.exp (2*Real.pi*Complex.I/N)
  have hN : 0<N := Nat.succ_pos _
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N hN.ne'
  refine ⟨N,z,hN,hz,hz.norm'_eq_one hN.ne',?_⟩
  intro x hx hd
  have hp := Finset.le_sup (f:=fun x=>max (cutP (D x) B).natDegree (signedP (D x)).natDegree) hx
  apply true_weighted_extraction _ hd B i h N z hz hi
  all_goals dsimp only [N]; omega

theorem uniform_prime_mark {κ:ℝ} {n B m:ℕ} (p:K[X]) (z z':ℂ)
    (hn:0<n) (hB:B≤4*n) (hd:κ*(n:ℝ)<p.natDegree) (hκ:0<κ) (hm:4≤κ*(m:ℝ))
    (hz:‖z‖=1) (hz':‖z'‖=1) :
    ‖Score5Weights.g B z z' p‖ ≤ (2*(m+1):ℕ) := by
  have hdp : 0<p.natDegree := by exact_mod_cast lt_trans (mul_pos hκ (by exact_mod_cast hn)) hd
  have hmn := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n : 0≤(n:ℝ))
  have hnm := mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg m : 0≤(m:ℝ))
  have H0 : 4*n≤p.natDegree*m := by
    exact_mod_cast (show 4*(n:ℝ)≤(p.natDegree:ℝ)*m by nlinarith only [hmn,hnm])
  have hq : B/p.natDegree≤m := by
    apply Nat.le_trans (Nat.div_le_div_right (hB.trans H0))
    rw [Nat.mul_comm,Nat.mul_div_cancel _ hdp]
  apply (Score5Weights.g_bound B z z' p hz hz').trans
  exact_mod_cast Nat.mul_le_mul_left 2 (Nat.succ_le_succ hq)
end
end Score5Grid
end
