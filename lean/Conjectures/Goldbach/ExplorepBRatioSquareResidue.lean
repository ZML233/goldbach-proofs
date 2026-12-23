import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter
open scoped Topology BigOperators

theorem Conjectures.Goldbach.ExplorepBRatioSquareResidue : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
    let G : ℝ := (((Finset.range N).filter (fun p => p.Prime ∧ (N-p).Prime)).card : ℝ)
    let x : ℕ × ℕ → ℝ := fun a => Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
    let y : ℕ × ℕ → ℝ := fun a => 1 - Real.cos (x a)
    let R : ℝ → ℝ := fun t => G + ∑ a ∈ S, (1 + t * y a)⁻¹
    let Q := S.filter (fun a => a.1 = a.2)
    Filter.Tendsto (fun t : ℝ => (1+2*t)*R t) (nhdsWithin (-(1:ℝ)/2) (Set.Ioi (-(1:ℝ)/2))) (nhds (Q.card : ℝ))) := by
  classical
  intro N hN hEven S G x y R Q
  let l := nhdsWithin (-(1:ℝ)/2) (Set.Ioi (-(1:ℝ)/2))
  have hy : ∀ a ∈ S, if a.1 = a.2 then y a = 2 else y a < 2 := by
    intro a ha
    have ha' : a ∈ (Finset.range N ×ˢ Finset.range N) ∧
        a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N-a.1*a.2).Prime :=
      Finset.mem_filter.mp ha
    have hq := ha'.2.1.two_le
    have hr := ha'.2.2.1.two_le
    have hRN : a.2 < N := Finset.mem_range.mp (Finset.mem_product.mp ha'.1).2
    split_ifs with he
    · change 1 - Real.cos (Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))) = 2
      rw [he, sub_self, abs_zero, zero_div, sub_zero, mul_one, Real.cos_pi]
      norm_num
    · have hqr : (a.1 : ℝ) < (a.2 : ℝ) := by
        exact_mod_cast lt_of_le_of_ne ha'.2.2.2.1 he
      have hqpos : (0:ℝ) < (a.1 : ℝ) := by exact_mod_cast (by omega : 0 < a.1)
      have hrpos : (0:ℝ) < (a.2 : ℝ) := by exact_mod_cast (by omega : 0 < a.2)
      have hlog : Real.log (a.1 : ℝ) < Real.log (a.2 : ℝ) := Real.log_lt_log hqpos hqr
      have hlogR : Real.log (a.2 : ℝ) < Real.log (N : ℝ) := Real.log_lt_log hrpos (by exact_mod_cast hRN)
      have hlogQ : 0 ≤ Real.log (a.1 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a.1))
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hd : 0 < (Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)) / Real.log (N : ℝ) := div_pos (sub_pos.mpr hlog) hlogN
      have hd' : (Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)) / Real.log (N : ℝ) < 1 := (div_lt_one hlogN).mpr (by linarith)
      have hx0 : 0 ≤ x a := by
        change 0 ≤ Real.pi * (1 - |_| / _)
        rw [abs_of_pos (sub_pos.mpr hlog)]
        exact mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hd'.le)
      have hxpi : x a < Real.pi := by
        change Real.pi * (1 - |_| / _) < Real.pi
        rw [abs_of_pos (sub_pos.mpr hlog)]
        nlinarith [mul_pos Real.pi_pos hd]
      have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hx0 le_rfl hxpi
      rw [Real.cos_pi] at hc
      change 1 - Real.cos (x a) < 2
      linarith
  have ht : Tendsto (fun t : ℝ => t) l (nhds (-(1:ℝ)/2)) := nhdsWithin_le_nhds
  have hcoef : Tendsto (fun t : ℝ => 1+2*t) l (nhds 0) := by
    convert (tendsto_const_nhds.add (tendsto_const_nhds.mul ht) :
      Tendsto (fun t : ℝ => 1+2*t) l (nhds (1+2*(-(1:ℝ)/2)))) using 1 <;> norm_num
  have hterm : ∀ a ∈ S, Tendsto (fun t : ℝ => (1+2*t)*(1+t*y a)⁻¹) l
      (nhds (if a.1 = a.2 then (1:ℝ) else 0)) := by
    intro a ha
    by_cases he : a.1 = a.2
    · have hya : y a = 2 := by simpa [he] using hy a ha
      rw [if_pos he]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin (a:=(-(1:ℝ)/2)) (s:=Set.Ioi (-(1:ℝ)/2))] with t ht'
      have hp : 0 < 1+2*t := by have : -(1:ℝ)/2 < t := ht'; linarith
      rw [hya, mul_comm t 2, mul_inv_cancel₀ (ne_of_gt hp)]
    · have hya : y a < 2 := by simpa [he] using hy a ha
      rw [if_neg he]
      have hd : 1+(-(1:ℝ)/2)*y a ≠ 0 := by linarith
      have hden : Tendsto (fun t : ℝ => 1+t*y a) l (nhds (1+(-(1:ℝ)/2)*y a)) :=
        tendsto_const_nhds.add (ht.mul tendsto_const_nhds)
      simpa only [zero_mul] using hcoef.mul (hden.inv₀ hd)
  have hs := tendsto_finsetSum S hterm
  have hG : Tendsto (fun t : ℝ => (1+2*t)*G) l (nhds 0) := by
    simpa only [zero_mul] using hcoef.mul (tendsto_const_nhds (x:=G))
  have hsum : (∑ a ∈ S, if a.1 = a.2 then (1:ℝ) else 0) = (Q.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [Q]
  have H := hG.add hs
  rw [zero_add, hsum] at H
  convert H using 1
  funext t
  change (1+2*t)*(G+∑ a ∈ S, (1+t*y a)⁻¹) = _
  rw [mul_add, Finset.mul_sum]
