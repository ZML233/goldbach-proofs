import Mathlib.Algebra.BigOperators.Field
import Conjectures.Goldbach.DswStepRoughFourthMoment.NarrowShell
import Conjectures.Goldbach.DswStepRoughFourthMoment.TrueRowEuler
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakSelected

section
-- RealCoprimeInv
open Finset Polynomial DSWWeak Score5Shell
namespace Score5Actual
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 900000 in
abbrev rows (K:Type) [Field K] [Fintype K] [DecidableEq K] (a H:ℕ) :=
  (Fintype.piFinset (fun _:Fin 4=>Seat6Partition.rows K a H)).filter DSWSharedReal.pairwise
set_option maxHeartbeats 900000 in
def wt (f:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (x:Rows K) := wt4 (rowweight f b H ds) x

set_option maxHeartbeats 900000 in
theorem no_prim (f:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (x:Rows K)
    (h:¬∀i,IsCoprime (x i).2 (x i).1) : wt f b H ds x=0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  unfold wt wt4
  apply prod_eq_zero (mem_univ i)
  have h0 : rowweight f b H ds (x i)=0 := by unfold rowweight; exact if_neg (fun hi0 => hi hi0.1)
  simp [pick4,h0]

set_option maxHeartbeats 900000 in
theorem normalized_sample (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t)
    (hn:∀s,‖ψ s‖=1) (hψ:∃s,ψ s≠1) (f:K[X]→ℂ) (b:K→ℂ)
    (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) :
    DSWSharedReal.sample DSWSharedReal.pairwise ψ f b a H ds r j =
      (∑x∈rows K a H,wt f b H ds x * infinityIndicator x a H j *
            Score5DSW.summed ψ (prodD x) (num4 x) r).re / (Fintype.card K:ℝ)^(4*(a+H)) := by
  rw [sample_selected _ ψ ha hn hψ]
  have hh (x:Rows K) :
      wt f b H ds x * infinityIndicator x a H j * Score5DSW.summed ψ (prodD x) (num4 x) r =
       (if window (prodD x) (X^(a-H)*num4 x) j then wt f b H ds x*cfreq ψ r (prodD x) (num4 x) else 0) /
         (((Fintype.card K:ℝ)^r:ℝ):ℂ) := by
    simp only [infinityIndicator,Score5DSW.summed,cfreq,Complex.ofReal_pow,Complex.ofReal_natCast]
    split_ifs <;> simp [mul_div_assoc]
  simp_rw [hh]
  rw [← Finset.sum_div,Complex.div_ofReal_re,div_div,pow_add]
  simp [wt,rows,mul_comm]



set_option maxHeartbeats 900000 in
theorem original_coprime_inverse (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t)
    (hn:∀s,‖ψ s‖=1) (hψ:∃s,ψ s≠1) (f:K[X]→ℂ) (b:K→ℂ)
    (a H j L B:ℕ) (ds:Multiset ℕ) (hH:1≤H) (hHa:H≤a)
    (hL:1≤L) (hLB:L≤B) (hBL:B+L+j=3*a+H) :
    DSWSharedReal.shell DSWSharedReal.pairwise ψ f b a H ds (Icc L B) j =
      (∑x∈rows K a H,wt f b H ds x *
       (infinityIndicator x a H j-infinityIndicator x a H (j+1)) *
       (∑i∈Icc 1 B,Score5DSW.renorm (prodD x) i *
        ∑l∈Ico (L-i) (L+i),∑h∈range (l+1),Score5DSW.undo (prodD x) h *
        Score5DSW.summed ψ (prodD x) (num4 x) (l-h))).re /
           (Fintype.card K:ℝ)^(4*(a+H)) := by
  unfold DSWSharedReal.shell
  simp_rw [normalized_sample ψ ha hn hψ, ←sub_div, ←Complex.sub_re,←Finset.sum_sub_distrib,
    show ∀(W s a b:ℂ), W*a*s-W*b*s=(W*(a-b))*s by intros;ring]
  rw [←Finset.sum_div,←Complex.re_sum,Finset.sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro x hx
  rw [←mul_sum]
  by_cases hp:∀i,IsCoprime (x i).2 (x i).1
  · rw [mul_assoc,mul_assoc]
    apply congrArg (fun v : ℂ => wt f b H ds x * v)
    apply actual_pairwise_window ψ ha hn hψ x a H j L B hH hHa _ _ hp
      (mem_filter.mp hx).2 hL hLB hBL
    · intro i;exact (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)).1
    · intro i;exact (mem_erase.mp (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)).2).2
  · simp [no_prim f b H ds x hp]
end
end Score5Actual
end
