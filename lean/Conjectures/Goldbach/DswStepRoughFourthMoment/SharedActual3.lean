import Conjectures.Goldbach.DswStepRoughFourthMoment.OneFrequency
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedAtoms3
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedFinalData

section
-- SharedActual3
open Finset Polynomial UniqueFactorizationMonoid DSWWeak
open scoped Classical ComplexConjugate
noncomputable section
namespace SharedRecip3
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 650000 in
theorem sample_via_pairs (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
   (cost:ℝ) (hcost:0≤cost)
   (pairBound:∀g:Score5Pool.pool (K:=K) a→ℂ,(∀p,‖g p‖=5) →
     (∑ o∈Seat6Conclude.sample K r j, ∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),∑p,‖pairValue ψ f b a H r ds o i l p g‖) ≤
      cost*(Fintype.card K:ℝ)^(4*(a+H)+r+j)):
   |DSWSharedReal.sample (fun x=>¬DSWSharedReal.pairwise x) ψ f b a H ds r j| ≤
       (24*ds.card+1:ℕ)*cost := by
  classical
  let N:=24*ds.card+1
  let Q:ℝ:=(Fintype.card K:ℝ)^(4*(a+H)+r+j)
  have hQ:0<Q:=by dsimp[Q];positivity
  let Ω:=Seat6Conclude.sample K r j
  let X:=Score5Mark.allRows K a H
  let U:=Score5Pool.pool (K:=K) a
  let A:=Aobs ψ f b a H r ds
  obtain ⟨c,μ,g,hc,hp,hs,hg,he⟩:=selector (α:=U) ds.card
  let E:=(fun (y:U→Fin 9) (k:ℕ) (o:Seat6Mixed.Obs K)=>∑i:Fin 4,∑l∈univ.filter (fun l:Fin 4=>i<l),
      ∑p:U,pairValue ψ f b a H r ds o i l p (g k y))
  let V(o:Seat6Mixed.Obs K):ℂ:=∑x∈X.filter (fun x=>¬DSWSharedReal.pairwise x), ∏k:Fin 4,A o k (x k)
  have eq (o:Seat6Mixed.Obs K) : V o=∑k∈range N,c k*∑y,(μ k y:ℂ)*E y k o :=by
    have het : X.filter (fun x=>¬DSWSharedReal.pairwise x) =
      X.filter (fun x=>¬Score5Markers.distinctRows (fun i=>labels a (x i))) := by
      apply filter_congr;intro x hx;rw [true_class a H x hx]
    unfold V;rw [het]
    exact rows_expand (Seat6Partition.rows K a H) (labels a) (A o) ds.card c μ g he
       (fun x _ hx =>active_card ψ f b a H r ds o x hx)
  have z1 (y:U→Fin 9) (k:ℕ): ‖∑o∈Ω,E y k o‖ ≤ cost*Q :=by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (pairBound (g k y) (hg k y))
    apply sum_le_sum;intro o _
    apply (norm_sum_le _ _).trans
    apply sum_le_sum;intro i _
    apply (norm_sum_le _ _).trans
    apply sum_le_sum;intro l _
    apply norm_sum_le
  have z2(k:ℕ): ‖∑y,(μ k y:ℂ)*(∑o∈Ω,E y k o)‖≤cost*Q:=by
    calc
      _≤∑y,‖(μ k y:ℂ)*(∑o∈Ω,E y k o)‖:=norm_sum_le _ _
      _≤∑y,μ k y*(cost*Q):=by
        apply sum_le_sum;intro y _
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp k y)]
        exact mul_le_mul_of_nonneg_left (z1 y k) (hp k y)
      _=_:=by rw [←sum_mul,hs,one_mul]
  have z3:‖∑o∈Ω,V o‖ ≤ N*(cost*Q):=by
    simp_rw [eq]
    rw [sum_comm];simp_rw [mul_sum];simp_rw [sum_comm (s:=Ω) (t:=univ)]
    simp_rw [←mul_assoc,←mul_sum,mul_assoc]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑k∈range N,‖c k‖*(cost*Q):=by
        apply sum_le_sum;intro k _
        rw [←mul_sum,norm_mul]
        exact mul_le_mul_of_nonneg_left (z2 k) (norm_nonneg _)
      _ ≤ _ :=by rw [←sum_mul];exact mul_le_mul_of_nonneg_right hc (mul_nonneg hcost hQ.le)
  have heq:DSWSharedReal.sample (fun x=>¬DSWSharedReal.pairwise x) ψ f b a H ds r j=
      (∑o∈Ω,V o).re /Q:=by
    have ep (o:Seat6Mixed.Obs K) : (V o).re=DSWSharedReal.piece (fun x=>¬DSWSharedReal.pairwise x)
        (DSWSharedReal.atom ψ f b a H r ds o.1 o.2.1 o.2.2) a H := by
      simp only [V,X,A,Aobs,Score5Mark.allRows,DSWSharedReal.piece,DSWSharedReal.quadTerm,pick4]
      congr 1
      apply Finset.sum_congr
      · ext x; simp only [Finset.mem_filter]
      · intro x hx; apply Finset.prod_congr rfl; intro k hk; split_ifs <;> rfl
    rw [Complex.re_sum]
    simp only [ep,Ω,Seat6Conclude.sample,sum_product,sum_filter,DSWSharedReal.sample,Q]
  rw [heq,abs_div,abs_of_pos hQ,div_le_iff₀ hQ]
  exact (Complex.abs_re_le_norm _).trans (z3.trans_eq (by ring))
end SharedRecip3
end
end
