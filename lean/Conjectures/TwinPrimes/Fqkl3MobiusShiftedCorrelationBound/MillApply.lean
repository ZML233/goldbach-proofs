import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillIterTrace
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillIterODE
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JTrace
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JRadius
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/- Adapted from PrimeGap186Kloosterman2Correlation, JApply.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115, revision
   f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Moving
open Dwork Dwork.Birch
open Dwork.Birch.JDisk Filter Topology Finset
open scoped Matrix.Norms.Elementwise

section Product

variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R] [CompleteSpace R]
    {N J J' : Matrix ι ι R} {T S V : ℕ → ℕ → Matrix ι ι R} {u v : ℝ}

private theorem summable_product (hu : 0 < u) (hv : 0 < v) (hvu : v < u)
    (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ < u)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T i j‖ * u ^ i ≤ c * v ^ j)
    (hS : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖S i j‖ * u ^ i ≤ c * v ^ j) :
    Summable (Function.uncurry (fun i k => C N J i * T i k * S k 0)) := by
  let _ : CompleteSpace (Matrix ι ι R) := mat_complete
  obtain ⟨a, ha, h₁⟩ := hT
  obtain ⟨b, hb, h₂⟩ := hS
  have hI := summable_geometric_of_lt_one (div_nonneg (norm_nonneg J) hu.le)
    ((div_lt_one hu).mpr hJ)
  have hK := summable_geometric_of_lt_one (div_nonneg hv.le hu.le) ((div_lt_one hu).mpr hvu)
  have hprod := (hI.mul_left a).mul_of_nonneg (hK.mul_left b)
    (fun i => by dsimp; positivity) (fun k => by dsimp; positivity)
  refine Summable.of_norm_bounded hprod ?_
  rintro ⟨i,k⟩
  have ht := (le_div_iff₀ (pow_pos hu i)).mpr (h₁ i k)
  have hs := (le_div_iff₀ (pow_pos hu k)).mpr (h₂ k 0)
  rw [pow_zero, mul_one] at hs
  have hx := (norm_mat_mul_le (C N J i) (T i k)).trans
    (mul_le_mul (norm_C hN le_rfl i) ht (norm_nonneg _) (by positivity))
  refine (norm_mat_mul_le _ _).trans ((mul_le_mul hx hs (norm_nonneg _) (by positivity)).trans_eq ?_)
  dsimp only
  rw [div_pow, div_pow]
  field_simp

private theorem U_compose (hu : 0 < u) (hv : 0 < v) (hvu : v < u)
    (hN : ‖N‖ ≤ 1) (hJ : ‖J‖ < u) (hJ' : ‖J'‖ < u)
    (hT : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖T i j‖ * u ^ i ≤ c * v ^ j)
    (hS : ∃ c : ℝ, 0 < c ∧ ∀ i j, ‖S i j‖ * u ^ i ≤ c * v ^ j)
    (hV : ∀ i, HasSum (fun k => T i k * S k 0) (V i 0))
    (hU : ∀ k, U N J T k = U N J T 0 * C N J' k) :
    U N J V 0 = U N J T 0 * U N J' S 0 := by
  let _ : CompleteSpace (Matrix ι ι R) := mat_complete
  calc
    _ = ∑' i, ∑' k, C N J i * T i k * S k 0 := by
      refine tsum_congr fun i => ?_
      simp_rw [mul_assoc]
      exact ((hV i).mul_left (C N J i)).tsum_eq.symm
    _ = ∑' k, ∑' i, C N J i * T i k * S k 0 :=
      (summable_product hu hv hvu hN hJ hT hS).tsum_comm.symm
    _ = _ := by
      refine Eq.trans ?_ ((summable_U hu hJ' hN le_rfl hS 0).tsum_mul_left (U N J T 0))
      refine tsum_congr fun k => ?_
      rw [(summable_U hu hJ hN le_rfl hT k).tsum_mul_right, ← mul_assoc, ← hU]
      rfl

end Product

variable {p : ℕ} [Fact p.Prime] {m : ℕ → Coeff p}

private theorem small_large (p : ℕ) [Fact p.Prime] : (millD p).1 < (millE p).1 := by
  have h := pow_lt_pow_right₀ (millD_gt p) (Fact.out : p.Prime).one_lt
  rw [pow_one] at h
  exact h

private theorem column_step (r i : ℕ) :
    HasSum (fun k => single (m r) i k * T m r k 0) (T m (r+1) i 0) := by
  rw [T_succ]
  let f := fun k => single (m r) i k * T m r k 0
  have ht : HasSum f (∑ k ∈ range (p*i+1), f k) := by
    refine hasSum_sum_of_ne_finset_zero (fun k hk => ?_)
    simp only [mem_range, Nat.lt_succ_iff] at hk
    simp [f, single_apply, hk]
  have he : (∑ k ∈ range (p*i+1), f k) = ∑ k ∈ range (p*i+1),
      m r (p*i-k) * T m r k 0 := by
    refine sum_congr rfl fun k hk => ?_
    simp [f, single_apply, Nat.le_of_lt_succ (mem_range.mp hk)]
  rw [he] at ht
  exact ht

variable {A D J : ℕ → Block p}
    (hm : Step m D) (hd : ∀ r, Decay (m r))
    (hJ : ∀ r, ‖J r‖ < (millE p).1)
    (hl : ∀ r, J r * D r = 1) (hr : ∀ r, D r * J r = 1)
    (h0 : A 0 = 1)
    (hA : ∀ r, A (r+1) = U N9 (J (r+1)) (single (m r)) 0 * A r)

include hm hd hJ hl hr h0 hA

theorem U_iter {r : ℕ} (h : 1 ≤ r) :
    A r = U N9 (J r) (T m r) 0 := by
  induction r, h using Nat.le_induction with
  | base =>
    rw [hA,h0,mul_one]
    have he : single (m 0) = T m 1 := by
      funext i j
      rw [single_apply,T_one]
    rw [he]
  | succ r h ih =>
    have hD := T_bound (a := fun _ => m r) (fun _ => hd r) (le_refl 1)
    have hR := T_bound hd h
    have hU := U_eq (millE p).2 (hJ (r+1)) (norm_N9_le _) le_rfl (hl (r+1))
      (hr r) hD (step_one (hm r))
    rw [hA, ih]
    exact (U_compose (millE p).2 (millD p).2 (small_large p) (norm_N9_le _)
      (hJ (r+1)) (hJ r) hD hR (column_step (m := m) r) hU).symm

theorem orbit_trace {d l : ℕ} (hd' : 1 ≤ d) (hl' : 1 ≤ l)
    (eD : D (d*l) = D 0) (eJ : J (d*l) = J 0) :
    Matrix.trace (A (d*l)) = - ∑ j : (FqSubfield p d l)ˣ, Matrix.trace
        (evalH m (d*l) (teichLift p (j : FqSubfield p d l).1)) := by
  have ht : 1 ≤ d*l := Nat.mul_pos hd' hl'
  have hD := T_step hm (d*l)
  rw [eD] at hD
  have hh := trace_eq (millE p).2 (millD p).2 (hJ 0) (small_large p) (norm_N9_le _) le_rfl
    (hl 0) (hr 0) (T_bound hd ht) hD
  rw [U_iter hm hd hJ hl hr h0 hA ht,eJ,hh,← trace_teich hd hd' hl',
    Nat.cast_sub (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), Nat.cast_one,
    ← neg_mul, neg_sub]

end Kl3Mill.Moving
end
