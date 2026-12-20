import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Residual
import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.JointSieve

/-! A single label inside a slot. Other labels can be held fixed,
and the coefficient array need not be supported on an interval.
The sum ranges over all values of the currently free coordinate. -/

namespace GN06.EdgeCorrelation

open GN06.EdgeFourier Finset
open scoped ComplexConjugate
noncomputable section

variable {I J H : Finset ℤ} {a f g : ℤ → ℝ} {δ B : ℝ}

theorem one_error (I H : Finset ℤ) (a : ℤ → ℝ)
    (he : ∀ ξ : ℝ, ‖fourier J f ξ‖ ≤ δ) :
    ∑ t ∈ H, (corr I J a f t)^2 ≤ δ^2 * ∑ x ∈ I, (a x)^2 := by
  let K := H ∪ shifts I J
  let q := radius I + radius K + 1
  have : NeZero q := ⟨by unfold q; omega⟩
  have hI : radius I < q := by unfold q; omega
  have hK : radius K < q := by unfold q; omega
  have h (z : ZMod q) : ‖sample K (corr I J a f) z‖^2 ≤ δ^2 * ‖sample I a z‖^2 := by
    unfold sample
    rw [fourier_corr (show shifts I J ⊆ K from subset_union_right),norm_mul,
      Complex.norm_conj,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (he _) 2) (sq_nonneg _)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (show H ⊆ K from subset_union_left)
    (fun _ _ _ => sq_nonneg _))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos q) : (0:ℝ) < q)
  rw [← parseval hK]
  apply (sum_le_sum (fun z _ => h z)).trans
  rw [← mul_sum,parseval hI,mul_left_comm]

theorem shift_error (hJ : ∀ t ∈ H, ∀ x ∈ I, x+t ∈ J)
    (he : ∀ ξ : ℝ, ‖fourier J f ξ - fourier J g ξ‖ ≤ δ) (a : ℤ → ℝ) :
    ∑ t ∈ H, (∑ x ∈ I, a x * (f (x+t) - g (x+t)))^2 ≤ δ^2 * ∑ x ∈ I, (a x)^2 := by
  have hh : ∀ ξ : ℝ, ‖fourier J (fun x => f x - g x) ξ‖ ≤ δ :=
    fun ξ => by rw [fourier_sub]; exact he ξ
  apply le_trans _ (one_error I H a hh)
  refine sum_le_sum fun t ht => le_of_eq ?_
  rw [corr_shift]
  congr 1
  exact sum_congr rfl fun x hx => (ite_eq_left (hJ t ht x hx)).symm

theorem shift_bound (hJ : ∀ t ∈ H, ∀ x ∈ I, x+t ∈ J)
    (he : ∀ ξ : ℝ, ‖fourier J f ξ - fourier J g ξ‖ ≤ δ)
    (ha : ∀ x ∈ I, |a x| ≤ B) :
    ∑ t ∈ H, (∑ x ∈ I, a x * (f (x+t) - g (x+t)))^2 ≤ δ^2 * (I.card * B^2) := by
  apply (shift_error hJ he a).trans
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => by
    rw [← sq_abs (a x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha x hx) _

end
end GN06.EdgeCorrelation

namespace GN06.ColumnGraph.Concrete.Stage

open GN06.EdgeCorrelation GN06.EdgeFourier GN06.Segments Finset
noncomputable section
open scoped Classical

variable {S : Segment} {s j : ℕ} {I H : Finset ℤ} {l h r : ℤ} {a : ℤ → ℝ} {b : ℕ}

theorem single_label (st : Stage S s j) (hd : Distribution S s j)
    (hr : r.natAbs.Coprime (baseModulus S (2^s) j)) (hJ : ∀ t ∈ H, ∀ x ∈ I, x+t ∈ Icc l h)
    (hb : ∀ z ∈ Icc l h, inBand (scale (advance j)) (r + ((baseModulus S (2^s) j):ℤ)*z))
    (ha : ∀ x ∈ I, |a x| ≤ ((advance j):ℝ)^b) :
    ∑ t ∈ H, (∑ x ∈ I, a x * (progression (baseModulus S (2^s) j) r (PrimeWeights.F (baseModulus S (2^s) j)) (x+t) - progression (baseModulus S (2^s) j) r (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) (x+t)))^2 ≤
      (Rates.budget (advance j) (SizeBudget.length S s j))^2 * (I.card * (((advance j):ℝ)^b)^2) :=
  shift_bound hJ ((st.pair_estimate hd).frequency r hr l h hb) ha

set_option maxRecDepth 8192 in
theorem exceptional {k N : ℕ} {E : ℤ → ℝ} (hk : 0 < k) (hn : 0 < N)
    (hE : ∑ t ∈ H, (E t)^2 ≤
      (Rates.budget k N)^2 * (I.card * ((k:ℝ)^4)^2)) :
    (H.filter (fun t => (N:ℝ) < |E t| * (k:ℝ)^6)).card * k^244 ≤ I.card := by
  let T := H.filter (fun t => (N:ℝ) < |E t| * (k:ℝ)^6)
  have hx : (T.card:ℝ)*(N:ℝ)^2 ≤ (∑ t ∈ H, (E t)^2)*((k:ℝ)^6)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (show T ⊆ H from filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)) (sq_nonneg _))
    rw [← nsmul_eq_mul,← sum_const,sum_mul]
    exact sum_le_sum fun t ht => (pow_le_pow_left₀ (Nat.cast_nonneg N)
      (mem_filter.mp ht).2.le 2).trans_eq (by rw [mul_pow,sq_abs])
  change T.card * k^244 ≤ I.card
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos.mpr hn : (0:ℝ) < N) 2)
  calc
    _ = (T.card:ℝ)*(N:ℝ)^2 * (k:ℝ)^244 := by ring
    _ ≤ (Rates.budget k N)^2 * (I.card * ((k:ℝ)^4)^2) * ((k:ℝ)^6)^2 * (k:ℝ)^244 :=
      mul_le_mul_of_nonneg_right
        (hx.trans (mul_le_mul_of_nonneg_right hE (by positivity))) (by positivity)
    _ = (I.card:ℝ)*(Rates.budget k N * (k:ℝ)^132)^2 := by ring
    _ = _ := by rw [Rates.budget_ok hk]

set_option maxRecDepth 8192 in
theorem bad_shifts (st : Stage S s j) (hd : Distribution S s j)
    (hr : r.natAbs.Coprime (baseModulus S (2^s) j)) (hJ : ∀ t ∈ H, ∀ x ∈ I, x+t ∈ Icc l h)
    (hb : ∀ z ∈ Icc l h, inBand (scale (advance j)) (r + ((baseModulus S (2^s) j):ℤ)*z))
    (ha : ∀ x ∈ I, |a x| ≤ ((advance j):ℝ)^4) :
    (H.filter (fun t => ((SizeBudget.length S s j):ℝ) <
      |∑ x ∈ I, a x * (progression (baseModulus S (2^s) j) r (PrimeWeights.F (baseModulus S (2^s) j)) (x+t) - progression (baseModulus S (2^s) j) r (PrimeWeights.G (primes (baseModulus S (2^s) j) (advance j))) (x+t))| *
        ((advance j):ℝ)^6)).card * (advance j)^244 ≤ I.card :=
  exceptional st.large.pos st.pair_length (st.single_label hd hr hJ hb ha)

theorem catalog_bound (hj : 1 ≤ j) :
    2^8 * (spanSet (advance j)).card^8 ≤ 2^(32*cost j) := by
  have hp : 0 < cost j := Nat.mul_pos hj (copies_pos _)
  apply (Nat.mul_le_mul_left (2^8) (Nat.pow_le_pow_left (span_card (advance j)) 8)).trans
  rw [← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold advance
  omega

end
end GN06.ColumnGraph.Concrete.Stage
