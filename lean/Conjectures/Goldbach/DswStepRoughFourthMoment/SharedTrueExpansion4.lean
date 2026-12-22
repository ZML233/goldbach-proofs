import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedFourier4
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedMobius4

section
-- SharedTrueExpansion4
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWSharedMobius
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
lemma genuine_weight (ψ : K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ)
    (u c w A t:K[X]) :
  Seat6PrimitiveRow.term ψ f b a H r ds u c w A t =
    b (t.coeff (H-1)) * Seat6PrimitiveRow.term ψ f (fun _=>1) a H r ds u c w A t := by
  unfold Seat6PrimitiveRow.term
  split_ifs <;> ring


theorem true_expansion (ψ : K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ)
    (u c w A:K[X]) (hA:A≠0) (hH:0<H) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hnt:∃x,ψ x≠1) :
    (∑ t∈(Mi.V K H).erase 0, if IsCoprime t A then Seat6PrimitiveRow.term ψ f b a H r ds u c w A t else 0) =
    ∑ S ∈ (marks A).powerset, (-1:ℂ)^S.card * ∑ v:K, DSWSharedFourier.weight ψ b v *
      ∑ t∈((Mi.V K H).erase 0).filter (fun t=>∀ P∈S,P∣t),
      Mi.E ψ (X^H) (C v*t) * Seat6PrimitiveRow.term ψ f (fun _=>1) a H r ds u c w A t := by
  rw [row_mobius A hA H]
  apply sum_congr rfl;intro S hS
  congr 1
  calc _ = ∑ t∈((Mi.V K H).erase 0).filter (fun t=>∀ P∈S,P∣t),
             ∑ v:K, DSWSharedFourier.weight ψ b v *
               (Mi.E ψ (X^H) (C v*t) * Seat6PrimitiveRow.term ψ f (fun _=>1) a H r ds u c w A t) := by
           apply sum_congr rfl;intro t ht
           rw [genuine_weight ψ f b, DSWSharedFourier.fourier ψ b ha hn hnt (t.coeff (H-1)), Finset.sum_mul]
           apply sum_congr rfl;intro v hv
           rw [DSWSharedFourier.digit_phase ψ v t H hH (mem_erase.mp (mem_filter.mp ht).1).2,mul_assoc]
       _ = _ := by rw [sum_comm];apply sum_congr rfl;intro v hv;rw [Finset.mul_sum]



theorem puncture (S : Finset K[X]) (H:ℕ) (g:K[X]→ℂ) :
  (∑ t∈((Mi.V K H).erase 0).filter (fun t=>∀ P∈S,P∣t), g t) =
  (∑ t∈(Mi.V K H).filter (fun t=>∀ P∈S,P∣t), g t)-g 0 := by
  classical
  let T := (Mi.V K H).filter (fun t=>∀P∈S,P∣t)
  have h0 : 0∈T := mem_filter.mpr ⟨Mi.memV.mpr (by simp),by simp⟩
  have he : ((Mi.V K H).erase 0).filter (fun t=>∀P∈S,P∣t)=T.erase 0 := by ext t;simp [T,and_assoc,and_left_comm,and_comm]
  rw [he]; exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ h0)
end DSWSharedMobius
end
end
