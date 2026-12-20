import Mathlib
open Real Filter Set
open scoped Topology
/- The smooth positive extension and base phase below are from
TriangleLogSaving.Ir5.Phase by shioko-chan (e931e2b4f). -/
namespace Winding
noncomputable section

def liftPos (y : ℝ) := 1 + smoothTransition y * (y-1)

lemma liftPos_pos (y : ℝ) : 0 < liftPos y := by
  unfold liftPos
  by_cases h : 0 < y
  · nlinarith [smoothTransition.pos_of_pos h,smoothTransition.le_one y]
  rw [smoothTransition.zero_of_nonpos (le_of_not_gt h)]
  norm_num

lemma liftPos_eq {y : ℝ} (h : 1 ≤ y) : liftPos y = y := by
  unfold liftPos
  rw [smoothTransition.one_of_one_le h]
  ring

lemma liftPos_smooth (n : ℕ) : ContDiff ℝ n liftPos := by
  have hs : ContDiff ℝ n smoothTransition := smoothTransition.contDiff
  unfold liftPos
  fun_prop

def baseWave (y : ℝ) := y*(1-log (liftPos y / (2*π)))

lemma baseWave_smooth (n : ℕ) : ContDiff ℝ n baseWave := by
  have hp (y : ℝ) : liftPos y / (2*π) ≠ 0 := (div_pos (liftPos_pos _) (by positivity)).ne'
  have hl := liftPos_smooth n
  unfold baseWave
  fun_prop

lemma baseWave_d {y : ℝ} (hy : 1 < y) : deriv baseWave y = -log (y/(2*π)) := by
  have hp : 0 < y := by linarith
  have hl := ((hasDerivAt_id' y).div_const (2*π)).log (by positivity)
  have hd := (hasDerivAt_id' y).fun_mul (hl.const_sub 1)
  have e : baseWave =ᶠ[𝓝 y] fun t : ℝ => t*(1-log (t/(2*π))) := by
    filter_upwards [eventually_gt_nhds hy] with t ht
    unfold baseWave
    rw [liftPos_eq ht.le]
  rw [e.deriv_eq,hd.deriv]
  field_simp
  ring

lemma baseWave_d2 {y : ℝ} (hy : 1 < y) : iteratedDeriv 2 baseWave y = -(1/y) := by
  have hp : 0 < y := by linarith
  have hl := ((hasDerivAt_id' y).div_const (2*π)).log (by positivity)
  have e : deriv baseWave =ᶠ[𝓝 y] fun t : ℝ => -log (t/(2*π)) := by
    filter_upwards [eventually_gt_nhds hy] with t ht using baseWave_d ht
  rw [iteratedDeriv_succ,iteratedDeriv_one,e.deriv_eq,hl.fun_neg.deriv]
  field_simp

end
end Winding
