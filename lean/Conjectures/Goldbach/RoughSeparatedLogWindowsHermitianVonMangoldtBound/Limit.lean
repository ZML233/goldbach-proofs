import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Riesz
import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Major

noncomputable section
open Finset Filter
open scoped Classical
namespace LWin

open MeasureTheory
open scoped ComplexConjugate

open scoped Topology
variable {q k M : ℕ} [NeZero q] {δ : ℝ} {x : Fin k → ℝ}

private theorem first (χ : DirichletCharacter ℂ q) (hq : 3 ≤ q) (hp : χ.IsPrimitive)
    (t : ℝ) (c : Fin k → ℂ) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : Nodes x δ M)
    {η : ℝ} (he : 0 < η) (he' : η ≤ 1/16) :
    (∑ n ∈ Icc 1 M, coeff χ t η n * Pairs x c δ n).re ≤
      ((level q t δ + 13) / 2 + 9) * mass c := by
  have ht : Tendsto (fun X : ℝ =>
      ∑ n ∈ Icc 1 M, coefX χ t η X n * Pairs x c δ n) atTop
      (𝓝 (∑ n ∈ Icc 1 M, coeff χ t η n * Pairs x c δ n)) := by
    apply tendsto_finsetSum
    intro n _
    have h0 := tendsto_const_nhds (x:=(n:ℝ)) |>.div_atTop (tendsto_id : Tendsto (fun x:ℝ => x) atTop atTop)
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x:=(1:ℝ))).sub h0)
    simpa [coefX,Function.comp_def] using (h1.const_mul (coeff χ t η n)).mul_const (Pairs x c δ n)
  have hb := ((tendsto_const_nhds (x:=(level q t δ + 13) / 2 + 9)).add
    ((rate_lim he).mul_const (level q t δ + 15))).mul_const (mass c)
  rw [zero_mul,add_zero] at hb
  refine le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht) hb ?_
  filter_upwards [eventually_ge_atTop (max (M:ℝ) 2)] with X hX
  have ht' := (le_max_right _ _).trans hX
  exact major t c hd hd' hs ((Nat.le_floor (le_trans (le_max_left _ _) hX)))
    (coefX χ t η X) (by simp [coefX,coeff]) (rate_nn he ht') (riesz χ hq hp t he he' ht')

theorem limiting (χ : DirichletCharacter ℂ q) (hq : 3 ≤ q) (hp : χ.IsPrimitive)
    (t : ℝ) (c : Fin k → ℂ) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : Nodes x δ M) :
    (∑ n ∈ Icc 1 M, coeff χ t 0 n * Pairs x c δ n).re ≤
      (level q t δ / 2 + 16) * mass c := by
  let f := fun η => (∑ n ∈ Icc 1 M, coeff χ t η n * Pairs x c δ n).re
  have hf : Continuous f := by unfold f coeff; fun_prop
  refine le_trans (b:=((level q t δ + 13) / 2 + 9) * mass c) ?_ ?_
  · refine le_of_tendsto (hf.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1/16))]
      with η he he'
    exact first χ hq hp t c hd hd' hs he he'
  · exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
