import Conjectures.Goldbach.DswStepRoughFourthMoment.GridKernel3
import Mathlib.Algebra.BigOperators.Associated
import Conjectures.Goldbach.DswStepRoughFourthMoment.OneFrequency
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakCounting

section
-- ActualChildren
open Polynomial Finset DSWWeak Score5Actual Score5Shell
namespace Score5Branch
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def child (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r j i h:ℕ) (ds:Multiset ℕ) :=
    ∑x∈rows K a H,wt f b H ds x*infinityIndicator x a H j*
       Score5DSW.summed ψ (prodD x) (num4 x) r*Score5DSW.renorm (prodD x) i*
       Score5DSW.undo (prodD x) h
theorem active_type (f:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (x:Rows K)
    (hw:wt f b H ds x≠0) (k:Fin 4) : Seat6PrimitiveRow.dt (x k).1=ds := by
  by_contra h
  apply hw;unfold wt wt4;apply prod_eq_zero (mem_univ k)
  have hz:rowweight f b H ds (x k)=0:=by unfold rowweight;exact if_neg (fun hh=>h hh.2.2)
  simp [pick4,hz]
theorem bad_type (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r j i h:ℕ) (ds:Multiset ℕ)
     (hd:ds.sum≠a):child ψ f b a H r j i h ds=0 := by
  apply sum_eq_zero;intro x hx
  have ha: (x (0:Fin 4)).1∈Mi.M K a:=(mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 0)).1
  have hz:wt f b H ds x=0:=by
    by_contra hw;apply hd
    rw [← active_type f b H ds x hw 0,Seat6PrimitiveRow.dt,sum_natDegree_normalizedFactors]
    exact (Mi.miff.mp ha).2
  simp [hz]
theorem small_i (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r j i h n:ℕ) (ds:Multiset ℕ)
    (κ : ℝ) (hd : ∀ d ∈ ds, κ * (n : ℝ) < (d : ℝ)) (hi : 1 ≤ i) (hi' : (i : ℝ) ≤ κ * n) :
    child ψ f b a H r j i h ds=0 := by
  apply sum_eq_zero;intro x hx
  by_cases hw:wt f b H ds x=0
  · simp [hw]
  have hm (k:Fin 4) := Mi.miff.mp (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 k)).1
  have hsm : Score5DSW.smooth (prodD x) i=0 := by
    unfold Score5DSW.smooth
    apply card_eq_zero.mpr;apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨hmA,hpA⟩:=mem_filter.mp hA
    obtain ⟨hmo,hdeg⟩:=Mi.miff.mp hmA
    obtain ⟨p,hmP,hir,hp⟩:=Polynomial.exists_monic_irreducible_factor A
      (Polynomial.not_isUnit_of_natDegree_pos A (by omega))
    have hpd:=hpA p hir hp
    obtain ⟨k,_,hpk⟩:=(hir.prime.dvd_finsetProd_iff (fun k:Fin 4=>(x k).1)).1 hpd
    have hpS : p∈Score5Weighted.supp (x k).1 := Multiset.mem_toFinset.mpr
      ((Polynomial.mem_normalizedFactors_iff (hm k).1.ne_zero).mpr ⟨hir,hmP,hpk⟩)
    have hbig:=hd _ (active_degrees f b H ds x hw k p hpS)
    have hsmall:p.natDegree ≤ i:=hdeg ▸ Polynomial.natDegree_le_of_dvd hp hmo.ne_zero
    exact (not_lt_of_ge (le_trans (by exact_mod_cast hsmall) hi')) hbig
  simp [Score5DSW.renorm,hsm]

theorem child_bound (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t) (hn:∀s,‖ψ s‖=1)
    (hne:∃s,ψ s≠1) (f:K[X]→ℂ) (b:K→ℂ) (a H B r j i h n m:ℕ) (ds:Multiset ℕ) (κ:ℝ)
    (hn0:0<n) (hB:B≤4*n) (hκ:0<κ) (hm:4≤κ*(m:ℝ)) (hi:i≤B)
    (hd:∀d∈ds,κ*(n:ℝ)<(d:ℝ)) (hf:∀p,‖f p‖≤1) (M:ℝ)
    (hK:∀F:K[X]→ℂ,(∀p,‖F p‖≤1)→DSWMain.K4 ψ F b a H ds r j≤M) :
    ‖child ψ f b a H r j i h ds‖/(Fintype.card K:ℝ)^(4*(a+H)) ≤
      ((5*(2*(m+1):ℕ):ℝ)^(4*ds.card)*M)/(Fintype.card K:ℝ)^(i+h) := by
  apply GridKernel3.weighted_coprime_grid_bound ψ f b a H j r B i h ds hi
  intro z z' hz hz'
  apply single_frequency ψ ha hn hne f b a H B r j ds z z' _ M (by positivity) hf _ hK
  intro p hp
  exact Score5Grid.uniform_prime_mark p z z' hn0 hB (hd _ hp) hκ hm hz hz'
end
end Score5Branch
end
