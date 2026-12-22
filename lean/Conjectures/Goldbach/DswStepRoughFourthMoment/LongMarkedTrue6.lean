import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedBudget6
import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore

section
-- LongMarkedTrue6
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
namespace Seat6Long
open Seat6PrimitiveRow Seat6MarkedDivisors
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def kept (f:K[X]→ℂ) (ds:Multiset ℕ) (A:K[X]) : ℂ := if Squarefree A ∧ dt A=ds then W f A else 0
lemma kept_bound (f:K[X]→ℂ) (ds:Multiset ℕ) (hf:∀P,‖f P‖≤1) (A:K[X]) : ‖kept f ds A‖≤1 := by
  unfold kept;split_ifs
  · exact Seat6Terminal.coef_bound f hf A
  · simp
lemma selected_dvd (A:K[X]) (S:Finset K[X]) (hS:S⊆(normalizedFactors A).toFinset) : chosen S ∣ A :=
  (chosen_dvd_iff A A S hS).mpr (fun _ hp => dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp (hS hp)))
theorem actual_fourier_slice (ψ:K→ℂ) (f:K[X]→ℂ) (ds:Multiset ℕ) (u M w A C P:K[X]) (a H r:ℕ) (γ:K)
    (S : Finset K[X]) (hA:A≠0) (hS:S⊆(normalizedFactors A).toFinset) (hfct:chosen S*(C*P)=A) :
    (∑ t∈((Mi.V K H).erase 0).filter (fun t=>∀P∈S,P∣t),
      Mi.E ψ (X^H) (Polynomial.C γ*t)*term ψ f (fun _=>1) a H r ds u M w A t) =
    if (chosen S).natDegree < H then kept f ds A *
      punctured ψ M P (chosen S) C (X^(a-H)*u) (Polynomial.C γ) w r (H-(chosen S).natDegree) else 0 := by
  classical
  have hV := monic_chosen A hA S hS
  have hfilt : ((Mi.V K H).erase 0).filter (fun t=>∀P∈S,P∣t) =
      ((Mi.V K H).erase 0).filter (fun t=>chosen S∣t) := by
    apply filter_congr;intro t _;exact (chosen_dvd_iff A t S hS).symm
  rw [hfilt]
  split_ifs with hv
  · rw [← reindex_puncture ψ M P (chosen S) C (X^(a-H)*u) w γ H _ r hV rfl hv, mul_sum]
    apply sum_congr rfl; intro t ht
    by_cases hd : Squarefree A ∧ dt A=ds
    · rw [hfct];simp only [term,if_pos hd,kept,mul_one];ring
    · simp [term,kept,hd]
  · rw [window_empty _ hV.ne_zero H (by omega),sum_empty]
theorem true_denominator (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (b:K→ℂ) (ds:Multiset ℕ) (u M w A:K[X]) (a H r:ℕ) (hA:A≠0) (hH:0<H) :
    (∑ t∈(Mi.V K H).erase 0, if IsCoprime t A then term ψ f b a H r ds u M w A t else 0) =
    ∑ S∈(DSWSharedMobius.marks A).powerset, (-1:ℂ)^S.card * ∑ γ:K, DSWSharedFourier.weight ψ b γ *
      (if (chosen S).natDegree < H then kept f ds A *
      punctured ψ M 1 (chosen S) (A/chosen S) (X^(a-H)*u) (Polynomial.C γ) w r (H-(chosen S).natDegree) else 0) := by
  rw [DSWSharedMobius.true_expansion ψ f b a H r ds u M w A hA hH ha hn hnt]
  apply sum_congr rfl;intro S hS;congr 1
  apply sum_congr rfl;intro γ _;congr 1
  have hsub := mem_powerset.mp hS
  have hm := monic_chosen A hA S hsub
  apply actual_fourier_slice ψ f ds u M w A _ 1 a H r γ S hA hsub
  rw [mul_one]; exact EuclideanDomain.mul_div_cancel' hm.ne_zero (selected_dvd A S hsub)
end Seat6Long
end
end
