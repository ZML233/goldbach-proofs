import Conjectures.Erdos.P114.M0522
import Conjectures.Erdos.P114.M0435
noncomputable section
open Polynomial Finset
open scoped Topology BigOperators
namespace EHP
theorem weightedExteriorAtDegree_middle (B : ℂ[X]) (m : ℕ) (g H : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) (hH : AnalyticAt ℂ H 0) :
    iteratedDeriv m (weightedExteriorAtDegree B m g H) 0 / (m.factorial:ℂ) =
      ∑ j ∈ range (m+1), B.coeff j *
        PowerSeries.coeff j ((analyticTaylorSeries g)^j * analyticTaylorSeries H) := by
  let f (j : ℕ) (t : ℂ) := B.coeff j * (t^(m-j) * ((g t)^j * H t))
  have hf (j : ℕ) : AnalyticAt ℂ (f j) 0 :=
    analyticAt_const.mul ((analyticAt_id.pow _).mul ((hg.pow j).mul hH))
  have he : weightedExteriorAtDegree B m g H = fun t => ∑ j ∈ range (m+1), f j t := by
    funext t
    simp only [weightedExteriorAtDegree, f, sum_mul, mul_assoc]
  have hs (j : ℕ) : analyticTaylorSeries (f j) =
      PowerSeries.C (B.coeff j) * (PowerSeries.X^(m-j) *
        ((analyticTaylorSeries g)^j * analyticTaylorSeries H)) := by
    dsimp only [f]
    rw [analyticTaylorSeries_mul (fun _ : ℂ => B.coeff j)
        (fun t : ℂ => t^(m-j) * (g t^j * H t)) analyticAt_const
        ((analyticAt_id.pow (m-j)).mul ((hg.pow j).mul hH)), analyticTaylorSeries_const,
      analyticTaylorSeries_mul (fun t : ℂ => t^(m-j)) (fun t : ℂ => g t^j * H t)
        (analyticAt_id.pow (m-j)) ((hg.pow j).mul hH),
      analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id,analyticTaylorSeries_id,
      analyticTaylorSeries_mul (fun t : ℂ => g t^j) H (hg.pow j) hH, analyticTaylorSeries_pow g hg]
  rw [← analyticTaylorSeries_coeff,he,taylor_finset_sum _ f hf,map_sum]
  apply sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [hs,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',ite_eq_left (Nat.sub_le _ _)]
  rw [show m-(m-j)=j by omega]
end EHP
