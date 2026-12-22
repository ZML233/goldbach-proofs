import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedTrue6

section
-- LongMarkedReindex6
open Finset Polynomial
noncomputable section
namespace Seat6Long
open Seat6MarkedDivisors
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
abbrev Item (K:Type) [Field K] := K[X] × Finset K[X]
def allItems (K:Type) [Field K] [Fintype K] [DecidableEq K] (a:ℕ) : Finset (Item K) :=
  (Mi.M K a).biUnion fun A=>{A} ×ˢ (DSWSharedMobius.marks A).powerset
lemma mem_items (a:ℕ) (x:Item K) : x∈allItems K a ↔ x.1∈Mi.M K a ∧ x.2⊆DSWSharedMobius.marks x.1 := by
  classical
  obtain ⟨A,S⟩:=x
  simp [allItems]
def idx (P:K[X]) (x:Item K) : K[X] × K[X] := (chosen x.2,(x.1/chosen x.2)/P)
def markItems (a:ℕ) (T:Finset K[X]) (P:K[X]) : Finset (Item K) :=
  (allItems K a).filter fun x=>chosen x.2∈T ∧ P∣x.1/chosen x.2
lemma reconstruction (a:ℕ) (T:Finset K[X]) (P:K[X]) (hp:P.Monic) (x:Item K) (hx:x∈markItems a T P) :
    (idx P x).1*((idx P x).2*P)=x.1 ∧ (idx P x).2.Monic := by
  obtain ⟨hx,_,hP⟩:=mem_filter.mp hx
  obtain ⟨hA,hS⟩:=(mem_items a x).mp hx
  have hA':= (Mi.miff.mp hA).1
  have hV:=monic_chosen _ hA'.ne_zero _ hS
  have hAeq:=EuclideanDomain.mul_div_cancel' hV.ne_zero (selected_dvd x.1 x.2 hS)
  have hB:=(hV.of_mul_monic_left (hAeq.symm ▸ hA'))
  have hBeq:=EuclideanDomain.mul_div_cancel' hp.ne_zero hP
  exact ⟨by change chosen x.2*((x.1/chosen x.2/P)*P)=x.1;rw [mul_comm _ P,hBeq,hAeq],
     hp.of_mul_monic_left (hBeq.symm ▸ hB)⟩
lemma target_membership (a v:ℕ) (T:Finset K[X]) (hT:T⊆Mi.M K v) (P:K[X]) (hp:P.Monic) (x:Item K) (hx:x∈markItems a T P) :
    idx P x∈T ×ˢ Mi.M K (a-v-P.natDegree) := by
  have hV := (mem_filter.mp hx).2.1
  have hVM := Mi.miff.mp (hT hV)
  change (idx P x).1.Monic ∧ (idx P x).1.natDegree=v at hVM
  have hA := (Mi.miff.mp ((mem_items a x).mp (mem_filter.mp hx).1).1).2
  obtain ⟨hf,hC⟩:=reconstruction a T P hp x hx
  have he:=congrArg natDegree hf
  rw [natDegree_mul hVM.1.ne_zero (hC.mul hp).ne_zero,natDegree_mul hC.ne_zero hp.ne_zero,hA,hVM.2] at he
  exact mem_product.mpr ⟨hV,Mi.miff.mpr ⟨hC,(by omega)⟩⟩
lemma idx_inj (a:ℕ) (T:Finset K[X]) (P:K[X]) (hp:P.Monic) : Set.InjOn (idx P) (markItems a T P : Finset _) := by
  intro x hx y hy he
  have hA:x.1=y.1 := by
    rw [← (reconstruction a T P hp x hx).1,← (reconstruction a T P hp y hy).1,he]
  have hS := ((mem_items a x).mp (mem_filter.mp hx).1).2
  have hU := ((mem_items a y).mp (mem_filter.mp hy).1).2
  rw [←hA] at hU
  exact Prod.ext hA (chosen_injective x.1 hS hU (congrArg Prod.fst he))
theorem cost_reindex (a v:ℕ) (T:Finset K[X]) (hT:T⊆Mi.M K v) (P:K[X]) (hp:P.Monic)
    (cost:K[X]×K[X]→ℝ) (hn:∀ y,0≤cost y) :
    ∑ x∈markItems a T P,cost (idx P x) ≤ ∑ V∈T,∑ C∈Mi.M K (a-v-P.natDegree),cost (V,C) := by
  classical
  have hs:(markItems a T P).image (idx P) ⊆ T ×ˢ Mi.M K (a-v-P.natDegree) := by
    intro y hy;obtain ⟨x,hx,rfl⟩:=mem_image.mp hy;exact target_membership a v T hT P hp x hx
  calc _ = ∑ y∈(markItems a T P).image (idx P),cost y :=
         (Finset.sum_image (idx_inj a T P hp)).symm
       _ ≤ ∑ y∈T ×ˢ Mi.M K (a-v-P.natDegree),cost y :=
         sum_le_sum_of_subset_of_nonneg hs (fun y _ _=>hn y)
       _ = _ := by rw [sum_product]
end Seat6Long
end
end
