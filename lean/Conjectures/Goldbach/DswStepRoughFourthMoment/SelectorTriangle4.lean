import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedPoolAggregate4

section
-- SelectorTriangle4
open Finset Polynomial DSWSharedEnd
open scoped Classical
noncomputable section
namespace Score4DSW
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem pairNorm_cost (ψ:K→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
 (W:Seat6Mixed.Obs K→Fin 4→Fin 4→Score5Pool.pool (K:=K) a→ℂ)
 (F:Fin 4→K[X]→ℂ) (hF:∀k p,‖F k p‖≤1) (Z:ℝ) (hZ:0≤Z)
 (hM:∀d∈ds,∀f₀ f₁ f₂ f₃:K[X]→ℂ,(∀p,‖f₀ p‖≤1)→(∀p,‖f₁ p‖≤1)→(∀p,‖f₂ p‖≤1)→
 (∀p,‖f₃ p‖≤1)→mixedMark ψ f₀ f₁ f₂ f₃ b a H d r j ds ≤ Z)
 (hW:∀o∈Seat6Conclude.sample K r j,∀i l:Fin 4,i<l→∀p:Score5Pool.pool (K:=K) a,
 ‖W o i l p‖≤(5:ℝ)^(4*ds.card)*pairNorm ψ b a H p.val.natDegree r ds F i l p.val o) :
 (∑o∈Seat6Conclude.sample K r j,∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p,‖W o i l p‖)
  ≤ (6*(5:ℝ)^(4*ds.card)*(max 1 ds.card:ℕ)*Z)*(Fintype.card K:ℝ)^(4*(a+H)+r+j) :=by
  let Ω:=Seat6Conclude.sample K r j
  let U:=Score5Pool.pool (K:=K) a
  let sc:ℝ:=5^(4*ds.card)
  let V:=fun (i l:Fin 4) (p:U) (o:Seat6Mixed.Obs K)=>pairNorm ψ b a H p.val.natDegree r ds F i l p.val o
  have bound:=pool_pairs_bound ψ b a H r j ds F hF Z hZ hM
  calc
   _ ≤ ∑o∈Ω,∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:U,sc*V i l p o :=
    sum_le_sum fun o ho=>sum_le_sum fun i _=>sum_le_sum fun l hl=>sum_le_sum fun p _=>hW o ho i l (mem_filter.mp hl).2 p
   _ = sc*(∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p:U,∑o∈Ω,V i l p o) := by
    simp only [mul_sum]
    rw [sum_comm (s:=Ω) (t:=univ)]
    apply sum_congr rfl;intro i _
    rw [sum_comm (s:=Ω) (t:=univ.filter _)]
    apply sum_congr rfl;intro l _
    rw [sum_comm (s:=Ω) (t:=univ)]
   _ ≤ _ :=by
     refine (mul_le_mul_of_nonneg_left bound (by dsimp[sc];positivity)).trans_eq ?_
     dsimp [sc];ring
theorem cost_shift (m:ℕ) (Z:ℝ) : ((24*m+1:ℕ):ℝ)*(6*(5:ℝ)^(4*m)*(max 1 m:ℕ)*Z)=selectorCost m*Z :=by
  unfold selectorCost;push_cast;ring
end Score4DSW
end
end
