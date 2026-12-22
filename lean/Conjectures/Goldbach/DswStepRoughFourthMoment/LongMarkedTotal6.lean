import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedRows6

section
-- LongMarkedTotal6
open Finset Polynomial UniqueFactorizationMonoid
noncomputable section
namespace Seat6Long
open Seat6PrimitiveRow
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem long_total (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (f:K[X]→ℂ) (hf:∀P,‖f P‖≤1) (b:K→ℂ) (hb:∀x,‖b x‖≤1) (ds:Multiset ℕ) (u M w:K[X]) (a H r k:ℕ)
    (hm:M.Monic) (hr:M.natDegree=r) (hw0:w≠0) (hw:w.natDegree<M.natDegree) (hH:0<H) (hHa:H≤a) (hk:0<k)
    (T:Finset K[X]) (hT:∀P∈T,P.Monic ∧ Prime P ∧ P.natDegree≤a) :
    ∑ P∈T,‖Score4DSW.markedRow ψ f b a H P.natDegree ds P u M w‖ ≤
      ds.card*((Fintype.card K:ℝ)*H*((Fintype.card K:ℝ)^(a+1)*cap u a H r k)) := by
  let D:=fun A=>‖den ψ f b ds u M w A a H r‖
  have hrow (P) (hp:P∈T) : ‖Score4DSW.markedRow ψ f b a H P.natDegree ds P u M w‖ ≤
      ∑ A∈Mi.M K a, if P∣A then D A else 0 := by
    rw [←sum_filter,markedRow_as_den ψ f b ds u M w P a H r _ hm hr (hT P hp).1 rfl (hT P hp).2.2]
    exact norm_sum_le _ _
  refine (sum_le_sum hrow).trans ?_
  rw [sum_comm]
  calc _ ≤ ∑ A∈Mi.M K a, (ds.card:ℝ)*D A := by
         apply sum_le_sum;intro A hA
         by_cases hd:dt A=ds
         · have hsub:(T.filter fun P=>P∣A) ⊆ (normalizedFactors A).toFinset := by
             intro P hp;obtain ⟨hmem,hdiv⟩:=mem_filter.mp hp
             exact Multiset.mem_toFinset.mpr ((Polynomial.mem_normalizedFactors_iff (Mi.miff.mp hA).1.ne_zero).mpr
               ⟨(hT P hmem).2.1.irreducible,(hT P hmem).1,hdiv⟩)
           have hfac:(normalizedFactors A).toFinset.card≤ds.card := by
             rw [←hd,dt,Multiset.card_map,Multiset.card_toFinset]
             exact Multiset.card_le_card (Multiset.dedup_le _)
           rw [←sum_filter,Finset.sum_const,nsmul_eq_mul]
           apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
           exact_mod_cast (card_le_card hsub).trans hfac
         · have hv:D A=0 := by simp [D,den,term,hd]
           simp [hv]
       _ = (ds.card:ℝ)*∑ A∈Mi.M K a,D A := (Finset.mul_sum ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left (sum_norm_den ψ ha hn hnt f hf b hb ds u M w a H r k hm hr hw0 hw hH hHa hk) (by positivity)
end Seat6Long
end
end
