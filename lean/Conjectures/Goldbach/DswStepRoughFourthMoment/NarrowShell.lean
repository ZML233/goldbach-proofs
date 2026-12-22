import Conjectures.Goldbach.DswStepRoughFourthMoment.NarrowWindow
import Conjectures.Goldbach.DswStepRoughFourthMoment.NumeratorRef
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakTuple

section
-- NarrowShell
open Polynomial Finset DSWWeak
namespace Score5Shell
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def pairwise (x : Rows K) := ∀ i l : Fin 4, i≠l → IsCoprime (x i).1 (x l).1
def infinityIndicator (x : Rows K) (a H j:ℕ) : ℂ := if window (prodD x) (X^(a-H)*num4 x) j then 1 else 0

theorem numerator_package (x:Rows K) (a H:ℕ) (hH:1≤H) (hHa:H≤a)
    (hA:∀ i, (x i).1∈Mi.M K a) (ht:∀ i,(x i).2∈Mi.V K H)
    (hprim:∀ i,IsCoprime (x i).2 (x i).1) (hp:pairwise x) :
    prodD x ≠ 0 ∧ (prodD x).natDegree=4*a ∧ num4 x≠0 ∧
      IsCoprime (prodD x) (num4 x) ∧ (num4 x).natDegree<3*a+H := by
  have hm (i) := Mi.miff.mp (hA i)
  have hz := Score5Ref.DswCoprimeRowNumerator K 4
    (fun i=>(x i).1) (fun i=>signed i (x i).2) (by decide)
    (fun i=>⟨(hm i).1,by rw [(hm i).2];omega, by
      unfold signed
      split_ifs <;> first | exact hprim i | exact (hprim i).neg_left⟩) hp
  refine ⟨(monic_prod_of_monic _ _ (fun i _ => (hm i).1)).ne_zero,?_,hz.1,hz.2.symm,?_⟩
  · unfold prodD
    rw [natDegree_prod_of_monic _ _ (fun i _ => (hm i).1)]
    simp [fun i => (hm i).2]
  · unfold num4
    have hbound : ∀i:Fin 4, (signed i (x i).2).natDegree ≤ H-1 := by
      intro i
      have H0 := Mi.memV.mp (ht i)
      have hT : (x i).2.natDegree < H := by
        by_cases hz : (x i).2=0
        · simp [hz]; omega
        · exact (natDegree_lt_iff_degree_lt hz).mpr H0
      unfold signed;split
      · omega
      · rw [Polynomial.natDegree_neg];omega
    suffices H' : (∑ i, signed i (x i).2 * ∏ k ∈ univ.erase i, (x k).1).natDegree ≤ (H-1)+3*a by omega
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_mul_le.trans (Nat.add_le_add (hbound i) ?_)
    rw [natDegree_prod_of_monic _ _ (fun k _ => (hm k).1)]
    simp [fun i => (hm i).2,Finset.card_erase_of_mem]

theorem window_shadow (x:Rows K) (a H j:ℕ) (hH:1≤H) (hHa:H≤a)
    (hd0:prodD x ≠ 0) (hd:(prodD x).natDegree=4*a) (hz:num4 x≠0)
    (hb:(num4 x).natDegree<3*a+H) :
    infinityIndicator x a H j - infinityIndicator x a H (j+1) =
      if (num4 x).natDegree+j+1=3*a+H then 1 else 0 := by
  have hx : X^(a-H)*num4 x≠0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hz
  have hxdeg : (X^(a-H)*num4 x).natDegree = a-H+(num4 x).natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hz,natDegree_X_pow]
  have hrem : (X^(a-H)*num4 x)%(prodD x)=X^(a-H)*num4 x := by
    apply (Polynomial.mod_eq_self_iff hd0).mpr
    rw [degree_eq_natDegree hx,degree_eq_natDegree hd0]
    exact_mod_cast (show (X^(a-H)*num4 x).natDegree<(prodD x).natDegree by omega)
  simp only [infinityIndicator,window,hrem,hx,false_or,hxdeg,hd]
  split_ifs <;> first | omega | norm_num <;> omega

theorem actual_pairwise_window (ψ:K→ℂ)
    (ha:∀s t,ψ (s+t)=ψ s*ψ t) (hn:∀s,‖ψ s‖=1) (ht0:∃s,ψ s≠1)
    (x:Rows K) (a H j L B:ℕ) (hH:1≤H) (hHa:H≤a)
    (hA:∀i,(x i).1∈Mi.M K a) (ht:∀i,(x i).2∈Mi.V K H)
    (hprim:∀i,IsCoprime (x i).2 (x i).1) (hp:pairwise x)
    (hL:1≤L) (hLB:L≤B) (hBL:B+L+j=3*a+H) :
    (infinityIndicator x a H j - infinityIndicator x a H (j+1)) *
      (∑ r∈Icc L B, Score5DSW.summed ψ (prodD x) (num4 x) r) =
    (infinityIndicator x a H j - infinityIndicator x a H (j+1)) *
      ∑ i∈Icc 1 B,Score5DSW.renorm (prodD x) i *
        ∑ l∈Ico (L-i) (L+i),∑ h∈range (l+1),Score5DSW.undo (prodD x) h *
          Score5DSW.summed ψ (prodD x) (num4 x) (l-h) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := numerator_package x a H hH hHa hA ht hprim hp
  rw [window_shadow x a H j hH hHa h1 h2 h3 h5]
  split_ifs with he
  · simp only [one_mul]
    exact Score5DSW.actualWindow ψ ha hn ht0 _ _ h1 h3 h4 L B hL hLB (by omega)
  · simp
end
end Score5Shell
end
