import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0447
import Conjectures.Erdos.P114.M0028
section
noncomputable section
open scoped BigOperators
namespace EHP
set_option maxHeartbeats 800000 in
theorem symmetric_row_sum_bound {ι : Type*} (K : ι → ι → ℝ) (a : ι → ℝ) (T : ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hKs : ∀ i j, K i j = K j i)
    (hrow : ∀ i, Summable (K i)) (hT : ∀ i, (∑' j, K i j) ≤ T)
    (ha : ∀ i, 0 ≤ a i) (ha2 : Summable (fun i => (a i)^2)) :
    Summable (fun ij : ι × ι => K ij.1 ij.2*a ij.1*a ij.2) ∧
      (∑' ij : ι × ι, K ij.1 ij.2*a ij.1*a ij.2) ≤ T*(∑' i, (a i)^2) := by
  let A : ι × ι → ℝ := fun ij => (a ij.1)^2*K ij.1 ij.2
  have hA0 (ij : ι × ι) : 0 ≤ A ij := by
    change 0 ≤ (a ij.1)^2*K ij.1 ij.2
    exact mul_nonneg (sq_nonneg (a ij.1)) (hK ij.1 ij.2)
  have hrows (i : ι) : Summable (fun j => A (i,j)) := by
    change Summable (fun j => (a i)^2*K i j)
    exact (hrow i).mul_left ((a i)^2)
  have hrowBound (i : ι) : (∑' j, A (i,j)) ≤ T*(a i)^2 := by
    simp only [A, tsum_mul_left]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hT i) (sq_nonneg (a i))
  have houter : Summable (fun i => ∑' j, A (i,j)) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg (fun j => hA0 (i,j)))
      hrowBound (ha2.mul_left T)
  have hA : Summable A := (summable_prod_of_nonneg hA0).mpr ⟨hrows, houter⟩
  have hABound : (∑' ij, A ij) ≤ T*(∑' i, (a i)^2) := by
    rw [hA.tsum_prod]
    have hh := Summable.tsum_le_tsum hrowBound houter (ha2.mul_left T)
    simpa only [tsum_mul_left] using hh
  let B : ι × ι → ℝ := fun ij => A (ij.2,ij.1)
  have hB : Summable B := (Equiv.prodComm ι ι).summable_iff.mpr hA
  have hBsum : (∑' ij, B ij) = ∑' ij, A ij := (Equiv.prodComm ι ι).tsum_eq A
  let C : ι × ι → ℝ := fun ij => (A ij+B ij)/2
  have hC : Summable C := (hA.add hB).div_const 2
  have hbound (ij : ι × ι) : K ij.1 ij.2*a ij.1*a ij.2 ≤ C ij := by
    have hsq := mul_nonneg (hK ij.1 ij.2) (sq_nonneg (a ij.1-a ij.2))
    dsimp only [C, B, A]
    rw [← hKs ij.1 ij.2]
    nlinarith only [hsq]
  have hnonneg (ij : ι × ι) : 0 ≤ K ij.1 ij.2*a ij.1*a ij.2 := by
    exact mul_nonneg (mul_nonneg (hK _ _) (ha _)) (ha _)
  have hsum := Summable.of_nonneg_of_le hnonneg hbound hC
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' ij, C ij := Summable.tsum_le_tsum hbound hsum hC
    _ = ∑' ij, A ij := by
      simp only [C, tsum_div_const, hA.tsum_add hB, hBsum]
      ring
    _ ≤ _ := hABound
end EHP
end
end
section
noncomputable section
open scoped BigOperators
namespace EHP
def highPairKernel (n : ℕ) (x s : ℝ) (j k : ℕ) : ℝ :=
  if (j : ZMod n) = (k : ZMod n) ∧ 1 < ((j : ℝ)+(k : ℝ)-1)*x then
    curvedRayKernelBound (((j : ℝ)+(k : ℝ)-1)*x) |((j : ℝ)-(k : ℝ))*x| *
      s^(-((j : ℝ)+(k : ℝ))*x)
  else 0
theorem curvedRayKernelBound_nonneg (v m : ℝ) (hv : 1 < v) (hm : 0 ≤ m) :
    0 ≤ curvedRayKernelBound v m := by
  have hv0 : 0 < v := by linarith
  have hden : 0 < min (v-1) 1 := lt_min (by linarith) zero_lt_one
  unfold curvedRayKernelBound
  positivity
theorem highPairKernel_nonneg (n : ℕ) (x s : ℝ) (hs : 0 ≤ s) (j k : ℕ) :
    0 ≤ highPairKernel n x s j k := by
  unfold highPairKernel
  split_ifs with h
  · exact mul_nonneg (curvedRayKernelBound_nonneg _ _ h.2 (abs_nonneg _))
      (Real.rpow_nonneg hs _)
  · rfl
theorem highPairKernel_symm (n : ℕ) (x s : ℝ) (j k : ℕ) :
    highPairKernel n x s j k = highPairKernel n x s k j := by
  have hc : ((j : ZMod n) = (k : ZMod n) ∧ 1 < ((j : ℝ)+(k : ℝ)-1)*x) ↔
      ((k : ZMod n) = (j : ZMod n) ∧ 1 < ((k : ℝ)+(j : ℝ)-1)*x) := by
    simp only [eq_comm, add_comm]
  have hm : |((j : ℝ)-(k : ℝ))*x| = |((k : ℝ)-(j : ℝ))*x| := by
    rw [abs_mul, abs_mul, abs_sub_comm]
  unfold highPairKernel
  by_cases h : (j : ZMod n) = (k : ZMod n) ∧ 1 < ((j : ℝ)+(k : ℝ)-1)*x
  · rw [ite_eq_left h, ite_eq_left (hc.mp h), hm, add_comm (j : ℝ) (k : ℝ)]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hc.mpr hh))]
theorem high_pair_quadratic_bound (n : ℕ) (x s T H : ℝ) (a : ℕ → ℂ)
    (hs : 0 ≤ s) (hT0 : 0 ≤ T)
    (hrow : ∀ j, Summable (fun k => highPairKernel n x s (j+2) (k+2)))
    (hT : ∀ j, (∑' k, highPairKernel n x s (j+2) (k+2)) ≤ T)
    (ha : Summable (fun j => ‖a (j+2)‖^2))
    (haH : (∑' j, ‖a (j+2)‖^2) ≤ H^2) :
    Summable (fun jk : ℕ × ℕ => highPairKernel n x s (jk.1+2) (jk.2+2)*
      ‖a (jk.1+2)‖*‖a (jk.2+2)‖) ∧
      (∑' jk : ℕ × ℕ, highPairKernel n x s (jk.1+2) (jk.2+2)*
        ‖a (jk.1+2)‖*‖a (jk.2+2)‖) ≤ T*H^2 := by
  obtain ⟨hS, hb⟩ := symmetric_row_sum_bound
    (fun j k => highPairKernel n x s (j+2) (k+2))
    (fun j => ‖a (j+2)‖) T
    (fun j k => highPairKernel_nonneg n x s hs (j+2) (k+2))
    (fun j k => highPairKernel_symm n x s (j+2) (k+2)) hrow hT
    (fun j => norm_nonneg _) ha
  exact ⟨hS, hb.trans (mul_le_mul_of_nonneg_left haH hT0)⟩
def curvedLinearWeight (x s : ℝ) (q : ℕ) : ℝ :=
  curvedRayKernelBound ((q : ℝ)+2-x) ((q : ℝ)+2)*s^(-((q : ℝ)+2))
theorem curvedLinearWeight_nonneg (x s : ℝ) (hx : x < 1) (hs : 0 ≤ s) (q : ℕ) :
    0 ≤ curvedLinearWeight x s q := by
  have hv : 1 < (q : ℝ)+2-x := by have hq := Nat.cast_nonneg (α := ℝ) q; linarith
  exact mul_nonneg (curvedRayKernelBound_nonneg _ _ hv (by positivity))
    (Real.rpow_nonneg hs _)
theorem multiples_square_sum_bound (n : ℕ) (hn : 0 < n) (a : ℕ → ℂ) (H : ℝ)
    (ha : Summable (fun j => ‖a (j+2)‖^2))
    (haH : (∑' j, ‖a (j+2)‖^2) ≤ H^2) :
    Summable (fun q => ‖a (n*(q+2))‖^2) ∧
      (∑' q, ‖a (n*(q+2))‖^2) ≤ H^2 := by
  let f : ℕ → ℕ := fun q => n*(q+2)-2
  have he (q : ℕ) : f q+2 = n*(q+2) := by
    dsimp only [f]
    apply Nat.sub_add_cancel
    nlinarith
  have hf : Function.Injective f := by
    intro q r h
    have hh : n*(q+2) = n*(r+2) := by rw [← he q, ← he r, h]
    have hqr : q+2 = r+2 := mul_left_cancel₀ hn.ne' hh
    omega
  have hsum : Summable (fun q => ‖a (n*(q+2))‖^2) := by
    have hh := ha.comp_injective hf
    change Summable (fun q => ‖a (f q+2)‖^2) at hh
    simpa only [he] using hh
  refine ⟨hsum, ?_⟩
  apply le_trans (Summable.tsum_le_tsum_of_inj f hf
    (fun _ _ => sq_nonneg _) (fun q => by rw [he]) hsum ha) haH
theorem high_pair_linear_bound (n : ℕ) (hn : 0 < n) (x s H A : ℝ) (a : ℕ → ℂ)
    (hx : x < 1) (hs : 0 ≤ s) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (ha : Summable (fun j => ‖a (j+2)‖^2))
    (haH : (∑' j, ‖a (j+2)‖^2) ≤ H^2)
    (hw : Summable (fun q => (curvedLinearWeight x s q)^2))
    (hwA : (∑' q, (curvedLinearWeight x s q)^2) ≤ A^2) :
    Summable (fun q => ‖a (n*(q+2))‖*curvedLinearWeight x s q) ∧
      (∑' q, ‖a (n*(q+2))‖*curvedLinearWeight x s q) ≤ H*A := by
  obtain ⟨haq, hqH⟩ := multiples_square_sum_bound n hn a H ha haH
  exact nonnegative_cauchy_sum (fun q => ‖a (n*(q+2))‖)
    (curvedLinearWeight x s) H A (fun _ => norm_nonneg _)
    (curvedLinearWeight_nonneg x s hx hs) haq hw hH hA hqH hwA
end EHP
end
end
