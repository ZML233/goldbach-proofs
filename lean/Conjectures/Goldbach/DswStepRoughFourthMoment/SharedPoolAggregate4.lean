import Conjectures.Goldbach.DswStepRoughFourthMoment.PrimePool
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedPairAggregation4

section
-- SharedPoolAggregate4
open Finset Polynomial DSWSharedEnd DSWWeak
open scoped Classical
noncomputable section
namespace Score4DSW
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
lemma marked_wrong_degree (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (P u c w:K[X])
 (hP:P.Monic) (hi:Irreducible P) (hbad:P.natDegree∉ds) :
 markedRow ψ f b a H P.natDegree ds P u c w=0 :=by
  unfold markedRow
  apply sum_eq_zero
  intro v hv
  obtain ⟨hm,_⟩:=Mi.miff.mp (mem_product.mp hv).1
  have hf:= (Polynomial.mem_normalizedFactors_iff (mul_ne_zero hP.ne_zero hm.ne_zero)).mpr
               ⟨hi,hP,dvd_mul_right P v.1⟩
  have hne : Seat6PrimitiveRow.dt (P*v.1) ≠ ds :=by
    intro h;apply hbad;rw [←h]
    exact Multiset.mem_map.mpr ⟨P,hf,rfl⟩
  simp [wtA,rowweight,hne]
lemma pool_degree_bound (a:ℕ) (ds:Multiset ℕ) (G:K[X]→ℝ) (hG:∀p,0≤G p)
 (hbad:∀p,p.Monic→Irreducible p→p.natDegree∉ds→G p=0) :
 (∑p:Score5Pool.pool (K:=K) a,G p)≤∑ d∈ds.toFinset,∑p∈primes K d,G p :=by
  classical
  let U:=Score5Pool.pool (K:=K) a
  let V:=U.filter fun p=>p.natDegree∈ds
  let W:=ds.toFinset.biUnion (primes K)
  have hU {p:K[X]} (hp:p∈U) : p.Monic ∧ Irreducible p :=by
    obtain ⟨A,hA,hp'⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨hi,hm,_⟩:=(Polynomial.mem_normalizedFactors_iff (Mi.miff.mp hA).1.ne_zero).mp (Multiset.mem_toFinset.mp hp')
    exact ⟨hm,hi⟩
  have hUV : (∑p∈U,G p)=(∑p∈V,G p) :=by
    symm;apply sum_subset (filter_subset ..);intro p hp hp'
    exact hbad p (hU hp).1 (hU hp).2 (by intro e;exact hp' (mem_filter.mpr ⟨hp,e⟩))
  have hVW : V⊆W :=by
    intro p hp;obtain ⟨hp,hpd⟩:=mem_filter.mp hp
    exact mem_biUnion.mpr ⟨p.natDegree,Multiset.mem_toFinset.mpr hpd,mem_filter.mpr ⟨Mi.miff.mpr ⟨(hU hp).1,rfl⟩,(hU hp).2⟩⟩
  rw [Finset.sum_coe_sort]
  calc
    _ = ∑p∈V,G p := hUV
    _ ≤ ∑p∈W,G p :=sum_le_sum_of_subset_of_nonneg hVW (fun _ _ _=>hG _)
    _ = _ :=by
      apply sum_biUnion
      intro i _ j _ hij;apply disjoint_left.mpr
      intro P hP hP';apply hij
      exact (Mi.miff.mp (mem_filter.mp hP).1).2.symm.trans (Mi.miff.mp (mem_filter.mp hP').1).2
theorem pool_pairs_bound (ψ:K→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
 (F:Fin 4→K[X]→ℂ) (hF:∀k p,‖F k p‖≤1) (Z:ℝ) (hZ:0≤Z)
 (hM:∀d∈ds,∀f₀ f₁ f₂ f₃:K[X]→ℂ,(∀p,‖f₀ p‖≤1)→(∀p,‖f₁ p‖≤1)→(∀p,‖f₂ p‖≤1)→
 (∀p,‖f₃ p‖≤1)→mixedMark ψ f₀ f₁ f₂ f₃ b a H d r j ds ≤ Z) :
 (∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑P:Score5Pool.pool (K:=K) a,
  ∑x∈Seat6Conclude.sample K r j,pairNorm ψ b a H (P.val.natDegree) r ds F i l P.val x)
   ≤ 6*(max 1 ds.card:ℕ)*Z*(Fintype.card K:ℝ)^(4*(a+H)+r+j) :=by
  refine le_trans ?_ (pairs_mixed_bound ψ b a H r j ds F hF Z hZ hM)
  apply sum_le_sum;intro i _
  apply sum_le_sum;intro l _
  let G:=fun (P:K[X])=>∑x∈Seat6Conclude.sample K r j,pairNorm ψ b a H P.natDegree r ds F i l P x
  have hG:∀p,0≤G p :=fun p=>sum_nonneg fun x _=>pair_pos ..
  have hbad (p:K[X]) (hm:p.Monic) (hi:Irreducible p) (hd:p.natDegree∉ds) : G p=0 :=by
    apply sum_eq_zero;intro x _
    unfold pairNorm;apply prod_eq_zero (mem_univ i)
    simp only [true_or,or_true,eq_self,ite_true]
    rw [marked_wrong_degree ψ _ b a H ds p _ _ _ hm hi hd,norm_zero]
  refine (pool_degree_bound a ds G hG hbad).trans_eq ?_
  apply sum_congr rfl;intro d _
  apply sum_congr rfl;intro p hp
  dsimp only [G];rw [(Mi.miff.mp (mem_filter.mp hp).1).2]
end Score4DSW
end
end
