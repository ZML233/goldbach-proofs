import Conjectures.Goldbach.DswStepRoughFourthMoment.MixedKernel3
import Conjectures.Goldbach.DswStepRoughFourthMoment.RealCoprimeInv
import Conjectures.Goldbach.DswStepRoughFourthMoment.UniformFrequencyGrid

section
-- GridKernel3
open Finset Polynomial DSWWeak Score5Weighted
open scoped Classical ComplexConjugate
noncomputable section
namespace GridKernel3
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]


theorem grid_bound (s:Finset (Rows K)) (A:Rows K→ℂ) (hmon:∀x∈s,∀i,(x i).1.Monic)
  (hcp:∀x∈s,DSWSharedReal.pairwise x) (B i h:ℕ) (hi:i≤B) (U:ℝ)
  (hU:∀z z':ℂ,‖z‖=1→‖z'‖=1→
       ‖∑ x∈s,A x*marks (Score5Weights.g B z z') x‖≤U) :
    ‖∑x∈s,A x * Score5DSW.renorm (prodD x) i * Score5DSW.undo (prodD x) h‖ ≤
      U/(Fintype.card K:ℝ)^(i+h) := by
  classical
  obtain ⟨N,z,hN,_,hz,hgrid⟩:=Score5Grid.common_grid s prodD B i h hi
  let ph:=fun v w:ℕ=>((z^i)⁻¹)^v*((z^h)⁻¹)^w
  let Z:=fun v w:ℕ=>∑x∈s,A x*marks (Score5Weights.g B (z^v) (z^w)) x
  have hg (x:Rows K) (hx:x∈s) :=
    hgrid x hx ((monic_prod_of_monic _ _ (fun k _=>hmon x hx k)).ne_zero)
  have he (x:Rows K) (hx:x∈s) (v w:ℕ) :
       ((cutP (prodD x) B).eval (z^v)*((z^i)⁻¹)^v)*
        ((signedP (prodD x)).eval (z^w)*((z^h)⁻¹)^w) =
        ph v w * marks (Score5Weights.g B (z^v) (z^w)) x := by
    have hr:=Score5Weights.factor_actual (fun k=>(x k).1) (fun k=>(hmon x hx k).ne_zero)
      (hcp x hx) B (z^v) (z^w)
    change _=ph v w*(∏ k, ∏ p∈Score5Weighted.supp (x k).1,Score5Weights.g B (z^v) (z^w) p)
    rw [←hr]
    dsimp [prodD,ph];ring
  have transform :
      (∑x∈s,A x*Score5DSW.renorm (prodD x) i*Score5DSW.undo (prodD x) h)=
       (∑v∈range N,∑w∈range N,ph v w*Z v w)/((N:ℂ)^2*(Fintype.card K:ℂ)^(i+h)) := by
    calc
      _ = ∑x∈s,(∑v∈range N,∑w∈range N,A x*(ph v w*marks (Score5Weights.g B (z^v) (z^w)) x))/
           ((N:ℂ)^2*(Fintype.card K:ℂ)^(i+h)) := by
        apply sum_congr rfl;intro x hx
        rw [mul_assoc,←hg x hx,mul_div_assoc',mul_sum]
        simp_rw [mul_sum,he x hx]
      _ = _ := by
        rw [←Finset.sum_div]
        congr 1
        rw [sum_comm (s:=s) (t:=range N)]
        apply sum_congr rfl;intro v _
        rw [sum_comm (s:=s) (t:=range N)]
        apply sum_congr rfl;intro w _
        dsimp [Z]
        rw [mul_sum];apply sum_congr rfl;intro x _;ring
  have hterm (v w:ℕ) : ‖ph v w*Z v w‖≤U := by
    simpa [ph,norm_mul,norm_pow,norm_inv,hz,Z] using hU (z^v) (z^w)
        (by simp [norm_pow,hz]) (by simp [norm_pow,hz])
  have hsum : ‖∑v∈range N,∑w∈range N,ph v w*Z v w‖ ≤ (N:ℝ)^2*U := by
    calc
      _ ≤ ∑v∈range N,‖∑w∈range N,ph v w*Z v w‖ := norm_sum_le _ _
      _ ≤ ∑v∈range N,∑_w∈range N,U := by
        apply sum_le_sum;intro v _
        exact (norm_sum_le _ _).trans (sum_le_sum fun w _=>hterm v w)
      _ = _ := by simp [sq,mul_assoc]
  rw [transform,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  have hn:(0:ℝ)<N:=by exact_mod_cast hN
  have hq:(0:ℝ)<Fintype.card K:=by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hn) (pow_pos hq _)) (pow_pos hq _)]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right hsum (pow_pos hq (i+h)).le


theorem weighted_coprime_grid_bound (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H j r B i h:ℕ)
  (ds:Multiset ℕ) (hi:i≤B) (Kbound:ℝ)
  (hK:∀z z':ℂ,‖z‖=1→‖z'‖=1→
   ‖∑x∈Score5Actual.rows K a H, Score5Actual.wt f b H ds x * Score5Shell.infinityIndicator x a H j *
     Score5DSW.summed ψ (prodD x) (num4 x) r * marks (Score5Weights.g B z z') x‖ /
        (Fintype.card K:ℝ)^(4*(a+H)) ≤ Kbound):
   ‖∑x∈Score5Actual.rows K a H, Score5Actual.wt f b H ds x * Score5Shell.infinityIndicator x a H j *
     Score5DSW.summed ψ (prodD x) (num4 x) r * Score5DSW.renorm (prodD x) i *
     Score5DSW.undo (prodD x) h‖ /(Fintype.card K:ℝ)^(4*(a+H)) ≤ Kbound/(Fintype.card K:ℝ)^(i+h) := by
  classical
  let q:ℝ:=Fintype.card K
  have hq:0<q:=by dsimp [q];exact_mod_cast Fintype.card_pos
  have hm (x:Rows K) (hx:x∈Score5Actual.rows K a H) (k:Fin 4) : (x k).1.Monic :=
      (Mi.miff.mp (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 k)).1).1
  have hcp (x:Rows K) (hx:x∈Score5Actual.rows K a H) := (mem_filter.mp hx).2
  apply (div_le_iff₀ (pow_pos hq _)).mpr
  rw [div_mul_eq_mul_div]
  exact grid_bound (Score5Actual.rows K a H) _ hm hcp B i h hi
    (Kbound*q^(4*(a+H))) (fun z z' hz hz' => (div_le_iff₀ (pow_pos hq _)).mp (hK z z' hz hz'))
end GridKernel3
end
end
