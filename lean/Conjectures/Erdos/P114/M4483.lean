import Conjectures.Erdos.P114.M4477
noncomputable section
open Polynomial Complex Set Finset
namespace EHP
def segmentPhaseDrop {m : ℕ} (ξ : Fin m → ℂ) (u : ℂ) (h s : ℝ) : ℝ :=
  (∑ i, (horizontalRootArgument (u⁻¹*ξ i) h (-s)-horizontalRootArgument (u⁻¹*ξ i) h s))/Real.pi
private theorem real_root_count_middle_at_orders (P : ℝ[X]) (n k j : ℕ)
    (hn : P.natDegree≤n) (hk : k≤n) (hj : j≤k) (s : ℝ) (hs : 0≤s) :
    realRootCountIn (derivative^[k] P) (Icc (-s) s) + P.roots.toFinset.card+j ≤
      realRootCountIn (derivative^[j] P) (Icc (-s) s)+n+k := by
  have hQ : (derivative^[j] P).natDegree≤n-j := (natDegree_iterate_derivative P j).trans
    (Nat.sub_le_sub_right hn j)
  have hmid := real_root_count_middle_lower_bound (derivative^[j] P) (k-j) (n-j) hQ
    (Nat.sub_le_sub_right hk j) (-s) s (by linarith)
  rw [←Function.iterate_add_apply,Nat.sub_add_cancel hj] at hmid
  have htot := real_root_count_le_iterated_derivative P j
  omega
theorem finite_slice_counts_from_phase (F : ℂ[X]) (hF : F.Monic) (k : ℕ) (hk : k≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (u : ℂ) (hu : ‖u‖=1) (h s : ℝ) (hs : 0<s) (hdir : (u^F.natDegree).im≠0)
    (hex : ∀ i, (u⁻¹*ξ i).im≠h) (j : ℕ) (hj : j≤k) :
    segmentPhaseDrop ξ u h s-1+((realSlice F u h).roots.toFinset.card:ℝ)+j-F.natDegree-k
      ≤ (realRootCountIn (derivative^[j] (realSlice F u h)) (Icc (-s) s):ℝ) := by
  let G := monicIteratedDerivative F k
  let P := realSlice F u h
  let R := derivative^[k] P
  let C₀ := (F.natDegree.descFactorial k:ℂ)*u^(k+G.natDegree)
  let ζ i := u⁻¹*ξ i
  have hu₀ : u≠0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hG := monicIteratedDerivative_monic F hF k hk
  have hR : R≠0 := realSlice_iterated_derivative_nonzero F hF u hu₀ h k hk hdir
  have hder := monicIteratedDerivative_identity F k hk
  have heval (x : ℝ) : R.eval x=(C₀*∏ i, ((x:ℂ)+(h:ℂ)*I-ζ i)).im := by
    dsimp only [R,P]
    rw [realSlice_iterated_derivative,hder,imaginaryPart_eval]
    simp only [eval_mul,eval_C,eval_comp,eval_add,eval_X]
    rw [show u*(x:ℂ)+u*(h:ℂ)*I=u*((x:ℂ)+(h:ℂ)*I) by ring,
      monic_eval_on_rotated_line G hG ξ hξ u _ hu₀]
    congr 1
    dsimp only [C₀,ζ]
    rw [pow_add]
    ring
  have hz (x : ℝ) (_ : x∈Icc (-s) s) (hx : Real.sin (horizontalProductPhase C₀ ζ h x)=0) :
      R.eval x=0 := by
    rw [heval,finite_product_im_phase]
    change (‖C₀‖*∏ i, ‖(x:ℂ)+(h:ℂ)*I-ζ i‖)*Real.sin (horizontalProductPhase C₀ ζ h x)=0
    rw [hx,mul_zero]
  have hphase := real_root_count_of_phase R hR (horizontalProductPhase C₀ ζ h) (-s) s
    (by linarith) (horizontalProductPhase_continuous C₀ ζ h hex).continuousOn hz
  simp only [horizontalProductPhase,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib] at hphase
  have hdrop : segmentPhaseDrop ξ u h s ≤ (realRootCountIn R (Icc (-s) s):ℝ)+1 :=
    (div_le_iff₀ Real.pi_pos).mpr (by simpa only [mul_comm Real.pi] using hphase)
  have hroll := real_root_count_middle_at_orders P F.natDegree k j (realSlice_natDegree_le F u h) hk hj s hs.le
  have hreal : (realRootCountIn R (Icc (-s) s):ℝ)+(P.roots.toFinset.card:ℝ)+j ≤
      (realRootCountIn (derivative^[j] P) (Icc (-s) s):ℝ)+F.natDegree+k := by exact_mod_cast hroll
  change segmentPhaseDrop ξ u h s-1+(P.roots.toFinset.card:ℝ)+j-F.natDegree-k≤_
  linarith only [hdrop,hreal]
end EHP
