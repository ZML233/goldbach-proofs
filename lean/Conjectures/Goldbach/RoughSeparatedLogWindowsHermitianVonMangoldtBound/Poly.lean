import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Gram

noncomputable section
open Finset Filter
open scoped Classical
namespace LWin

open MeasureTheory
open scoped ComplexConjugate

def Pairs {k : ℕ} (x : Fin k → ℝ) (c : Fin k → ℂ) (δ : ℝ) (n : ℕ) :=
  ∑ i, ∑ j ∈ univ.filter (fun j : Fin k => i < j),
    star (c i) * c j * (tent (x j - x i) δ (Real.log n):ℂ)

def Nodes {k : ℕ} (x : Fin k → ℝ) (δ : ℝ) (M : ℕ) :=
  ∀ i j, i < j → δ ≤ x j - x i ∧ Real.exp (x j - x i + δ) ≤ M

theorem Nodes.sep {k M : ℕ} {δ : ℝ} {x : Fin k → ℝ} (h : Nodes x δ M) :
    Sep x δ := fun i j hij => (h i j hij).1

theorem pairs_zero {k M n : ℕ} {δ : ℝ} {x : Fin k → ℝ} (h : Nodes x δ M)
    (hd : 0 < δ) (c : Fin k → ℂ) (hn : M < n) : Pairs x c δ n = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
  have hlt := ((h _ _ (mem_filter.mp hj).2).2.trans_lt (Nat.cast_lt.mpr hn))
  have hp : (0:ℝ) < n := (Real.exp_pos _).trans hlt
  have hl := (Real.lt_log_iff_exp_lt hp).mpr hlt
  rw [tent_zero hd ((show δ ≤ Real.log n - (x j - x i) by linarith).trans (le_abs_self _)),
    Complex.ofReal_zero,mul_zero]

theorem pairs_integral (ft : FT) {k : ℕ} {x : Fin k → ℝ} (c : Fin k → ℂ)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : Sep x δ) {n : ℕ} (hn : 2 ≤ n) :
    (∫ s, (wt x c δ s:ℂ) * e (s*(-Real.log n))) = δ * Pairs x c δ n := by
  rw [(wt_integral ft x c hd _).2]
  have hlog : δ ≤ Real.log n := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by exact_mod_cast hn))
    linarith [Real.log_two_gt_d9]
  unfold Pairs
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  split
  · rfl
  · rename_i h
    have hle : x j ≤ x i := by
      rcases lt_or_eq_of_le (not_lt.mp h) with h'|h'
      · linarith [hs _ _ h']
      · exact h' ▸ le_rfl
    rw [tent_zero hd ((show δ ≤ Real.log n - (x j - x i) by linarith).trans (le_abs_self _)),
      Complex.ofReal_zero,mul_zero]

def poly (a : ℕ → ℂ) (R : ℕ) (s : ℝ) :=
  ∑ n ∈ Icc 1 R, a n * e (s * (-Real.log n))

theorem poly_sum (ft : FT) {k M : ℕ} {x : Fin k → ℝ} (c : Fin k → ℂ)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) (hs : Nodes x δ M)
    {R : ℕ} (hr : M ≤ R) (a : ℕ → ℂ) (ha : a 1 = 0) :
    Integrable (fun s => wt x c δ s * (poly a R s).re) ∧
    (∫ s, wt x c δ s * (poly a R s).re) =
      δ * (∑ n ∈ Icc 1 M, a n * Pairs x c δ n).re := by
  let g := fun s => (wt x c δ s:ℂ) * poly a R s
  have hg : g = (fun s => ∑ n ∈ Icc 1 R, a n * ((wt x c δ s:ℂ) * e (s*(-Real.log n)))) := by
    funext s
    unfold g poly
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have hi (n : ℕ) : Integrable (fun s => a n * ((wt x c δ s:ℂ) * e (s*(-Real.log n)))) :=
    (wt_integral ft x c hd _).1.const_mul _
  have hgi : Integrable g := by
    rw [hg]
    exact integrable_finsetSum _ fun n _ => hi n
  have he : (∫ s, g s) = (δ:ℂ) * ∑ n ∈ Icc 1 M, a n * Pairs x c δ n := by
    have hr' : (∑ n ∈ Icc 1 M, a n * Pairs x c δ n) = ∑ n ∈ Icc 1 R, a n * Pairs x c δ n := by
      refine sum_subset (Icc_subset_Icc le_rfl hr) fun n hn hu => ?_
      have hmn : M < n := lt_of_not_ge fun h' => hu (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,h'⟩)
      rw [pairs_zero hs hd c hmn, mul_zero]
    rw [hg,integral_finsetSum _ (fun n _ => hi n),hr',mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [integral_const_mul]
    rcases eq_or_lt_of_le (mem_Icc.mp hn).1 with h|h
    · subst n; rw [ha,zero_mul,zero_mul,mul_zero]
    · rw [pairs_integral ft c hd hd' hs.sep h]
      ring
  have eg : (fun s => wt x c δ s * (poly a R s).re) = fun s => (g s).re := by
    funext s; simp [g,Complex.mul_re]
  rw [eg]
  refine ⟨hgi.re, (integral_re hgi).trans ?_⟩
  change (∫ s, g s).re = _
  rw [he]
  simp [Complex.mul_re]
