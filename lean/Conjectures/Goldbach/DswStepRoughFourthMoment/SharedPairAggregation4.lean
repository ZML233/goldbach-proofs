import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedSelectorGoal

section
-- SharedPairAggregation4
open Finset Polynomial DSWSharedEnd
open scoped Classical
noncomputable section
namespace Score4DSW
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem pair_perm (i l:Fin 4) (hil:i<l) :
 ∃ k m:Fin 4,∀ f g:Fin 4→ℝ,(∏t:Fin 4, if t=i ∨ t=l then f t else g t)=(f i*f l)*(g k*g m) := by
  fin_cases i <;> fin_cases l <;> try (norm_num at hil; done)
  · exact ⟨2,3,by intro f g;norm_num [Fin.prod_univ_four];ring⟩
  · exact ⟨1,3,by intro f g;norm_num [Fin.prod_univ_four];ring⟩
  · exact ⟨1,2,by intro f g;norm_num [Fin.prod_univ_four];ring⟩
  · exact ⟨0,3,by intro f g;norm_num [Fin.prod_univ_four];ring⟩
  · exact ⟨0,2,by intro f g;norm_num [Fin.prod_univ_four];ring⟩
  · exact ⟨0,1,by intro f g;norm_num [Fin.prod_univ_four];ring⟩
def pairNorm (ψ:K→ℂ) (b:K→ℂ) (a H d r:ℕ) (ds:Multiset ℕ)
 (F:Fin 4→K[X]→ℂ) (i l:Fin 4) (P:K[X]) (x:Seat6Mixed.Obs K) : ℝ :=
 ∏ k:Fin 4,if k=i ∨ k=l then ‖markedRow ψ (F k) b a H d ds P x.1 x.2.1 x.2.2‖
          else ‖Seat6Mixed.valR ψ b a H r ds (F k) x‖
lemma pair_pos (ψ:K→ℂ) (b:K→ℂ) (a H d r:ℕ) (ds:Multiset ℕ)
 (F:Fin 4→K[X]→ℂ) (i l:Fin 4) (P:K[X]) (x:Seat6Mixed.Obs K) :
  0≤pairNorm ψ b a H d r ds F i l P x :=by
  unfold pairNorm;apply prod_nonneg;intro k _;split <;> apply norm_nonneg
lemma degree_to_mixed (ψ:K→ℂ) (b:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ)
 (F:Fin 4→K[X]→ℂ) (i l:Fin 4) (hil:i<l) :
 ∃ k m:Fin 4,(∑P∈primes K d,∑x∈Seat6Conclude.sample K r j,pairNorm ψ b a H d r ds F i l P x) =
 mixedMark ψ (F i) (F l) (F k) (F m) b a H d r j ds * (Fintype.card K:ℝ)^(4*(a+H)+r+j) :=by
  obtain ⟨k,m,hkm⟩:=pair_perm i l hil
  refine ⟨k,m,?_⟩
  unfold mixedMark
  rw [div_mul_cancel₀ _ (by positivity),sum_comm]
  apply sum_congr rfl;intro x _
  rw [sum_mul]
  apply sum_congr rfl;intro P _
  exact hkm (fun k=>‖markedRow ψ (F k) b a H d ds P x.1 x.2.1 x.2.2‖)
   (fun k=>‖Seat6Mixed.valR ψ b a H r ds (F k) x‖)
theorem pairs_mixed_bound (ψ:K→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
 (F:Fin 4→K[X]→ℂ) (hF:∀k p,‖F k p‖≤1) (Z:ℝ) (hZ:0≤Z)
 (hM:∀d∈ds,∀f₀ f₁ f₂ f₃:K[X]→ℂ,(∀p,‖f₀ p‖≤1)→(∀p,‖f₁ p‖≤1)→(∀p,‖f₂ p‖≤1)→
 (∀p,‖f₃ p‖≤1)→mixedMark ψ f₀ f₁ f₂ f₃ b a H d r j ds ≤ Z) :
 (∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑d∈ds.toFinset,∑P∈primes K d,
  ∑x∈Seat6Conclude.sample K r j,pairNorm ψ b a H d r ds F i l P x)
   ≤ 6*(max 1 ds.card:ℕ)*Z*(Fintype.card K:ℝ)^(4*(a+H)+r+j) :=by
  let Q:ℝ:=(Fintype.card K:ℝ)^(4*(a+H)+r+j)
  have hQ:0≤Q:=by dsimp [Q];positivity
  have h1(i l:Fin 4)(hil:i<l)(d:ℕ)(hd:d∈ds.toFinset) :
    (∑P∈primes K d,∑x∈Seat6Conclude.sample K r j,pairNorm ψ b a H d r ds F i l P x)≤Z*Q :=by
    obtain ⟨k,m,e⟩:=degree_to_mixed ψ b a H d r j ds F i l hil
    rw [e]
    exact mul_le_mul_of_nonneg_right (hM d (Multiset.mem_toFinset.mp hd) _ _ _ _ (hF i) (hF l) (hF k) (hF m)) hQ
  have cnt : ∑i:Fin 4,(univ.filter (fun l:Fin 4=>i<l)).card=6 :=by decide
  have hcard : (ds.toFinset.card:ℝ)≤(max 1 ds.card:ℕ) :=by exact_mod_cast ds.toFinset_card_le.trans (Nat.le_max_right 1 _)
  calc
    _ ≤ ∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑d∈ds.toFinset,Z*Q :=
      sum_le_sum fun i _=>sum_le_sum fun l hl=>sum_le_sum fun d hd=>h1 i l (mem_filter.mp hl).2 d hd
    _ = 6*(ds.toFinset.card:ℝ)*(Z*Q) :=by
      simp only [Finset.sum_const,nsmul_eq_mul]
      simp_rw [←mul_assoc]
      rw [←sum_mul,←sum_mul,←sum_mul,←Nat.cast_sum,cnt];norm_num
    _ ≤ _ :=by
      change _ ≤ 6 * _ * Z * Q
      have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num :0≤(6:ℝ))) (mul_nonneg hZ hQ)
      linarith
end Score4DSW
end
end
