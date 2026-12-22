import Conjectures.Goldbach.DswStepRoughFourthMoment.ActualMarkedK4
import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkedRows6
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedFinalData
import Conjectures.Goldbach.DswStepRoughFourthMoment.TrueWeightedExtraction

section
-- LongMarkSelector6
open Finset Polynomial UniqueFactorizationMonoid Seat6PrimitiveRow DSWSharedReal
open scoped Classical ComplexConjugate
noncomputable section
namespace Seat6Gate
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
lemma atom_sum (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w:K[X]) :
    (∑v∈Seat6Partition.rows K a H,atom ψ f b a H r ds u c w v)=Seat6Mixed.valR ψ b a H r ds f (u,c,w) := by
  simp only [Seat6Mixed.valR,Seat6ExactRow.prim,Seat6Partition.rows,sum_product,atom]
lemma filtered_as_den (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w P:K[X]) (hp:P.Monic) (hp':Irreducible P) :
   (∑v∈(Seat6Partition.rows K a H).filter (fun v=>P∈Score5Weighted.supp v.1),atom ψ f b a H r ds u c w v) =
    ∑ A∈(Mi.M K a).filter (fun A=>P∣A),Seat6Long.den ψ f b ds u c w A a H r := by
  simp only [sum_filter,Seat6Partition.rows,sum_product]
  apply sum_congr rfl;intro A hA
  have iff : P∈Score5Weighted.supp A ↔ P∣A := by
    rw [Score5Weighted.supp,Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff (Mi.miff.mp hA).1.ne_zero]
    simp [hp',hp]
  by_cases h:P∣A <;>simp [iff,h,Seat6Long.den,atom]
theorem marked_atom_sum (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w P:K[X])
   (hc:c∈Mi.M K r) (hp:P.Monic) (hp':Irreducible P) (hd:P.natDegree≤a) :
   (∑v∈(Seat6Partition.rows K a H).filter (fun v=>P∈Score5Weighted.supp v.1),atom ψ f b a H r ds u c w v) =
    Score4DSW.markedRow ψ f b a H P.natDegree ds P u c w := by
  rw [filtered_as_den ψ f b a H r ds u c w P hp hp']
  exact (Seat6Long.markedRow_as_den ψ f b ds u c w P a H r _ (Mi.miff.mp hc).1 (Mi.miff.mp hc).2 hp rfl hd).symm
lemma filtered_absent (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w P:K[X]) (hd:P.natDegree∉ds) :
   (∑v∈(Seat6Partition.rows K a H).filter (fun v=>P∈Score5Weighted.supp v.1),atom ψ f b a H r ds u c w v)=0 := by
  apply sum_eq_zero;intro v hv
  have hP: P∈normalizedFactors v.1 := Multiset.mem_toFinset.mp (mem_filter.mp hv).2
  have he:dt v.1≠ds:=by intro eq;apply hd;rw [←eq];exact Multiset.mem_map.mpr ⟨P,hP,rfl⟩
  simp [atom,term,he]
lemma marked_absent (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (u c w P:K[X])
    (hp:P.Monic) (hi:Irreducible P) (hd:P.natDegree∉ds) :
    Score4DSW.markedRow ψ f b a H P.natDegree ds P u c w=0 := by
  unfold Score4DSW.markedRow;apply sum_eq_zero;intro v hv
  obtain ⟨hB,_⟩:=mem_product.mp hv;have hmo:=(Mi.miff.mp hB).1
  have he:dt (P*v.1)≠ds := by
    intro eq;apply hd;rw [←eq]
    exact Multiset.mem_map.mpr ⟨P,(Polynomial.mem_normalizedFactors_iff (hp.mul hmo).ne_zero).mpr ⟨hi,hp,dvd_mul_right ..⟩,rfl⟩
  simp [DSWWeak.wtA,DSWWeak.rowweight,he]
lemma marked_greater (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (u c w P:K[X])
    (hds:ds.sum=a) (hp:P.Monic) (hi:Irreducible P) (hd:a<P.natDegree) :
    Score4DSW.markedRow ψ f b a H P.natDegree ds P u c w=0 := by
  apply marked_absent ψ f b a H ds u c w P hp hi
  intro hm;obtain ⟨m,he⟩:=Multiset.exists_cons_of_mem hm;rw [he,Multiset.sum_cons] at hds;omega
theorem marked_atom_exact (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w P:K[X])
   (hc:c∈Mi.M K r) (hp:P.Monic) (hp':Irreducible P) (hds:ds.sum=a) :
   (∑v∈(Seat6Partition.rows K a H).filter (fun v=>P∈Score5Weighted.supp v.1),atom ψ f b a H r ds u c w v) =
    Score4DSW.markedRow ψ f b a H P.natDegree ds P u c w := by
  by_cases hd:P.natDegree≤a
  · exact marked_atom_sum ψ f b a H r ds u c w P hc hp hp' hd
  · have hnot:P.natDegree∉ds:=by intro h;obtain ⟨m,he⟩:=Multiset.exists_cons_of_mem h;rw [he,Multiset.sum_cons] at hds;omega
    rw [filtered_absent ψ f b a H r ds u c w P hnot,marked_absent ψ f b a H ds u c w P hp hp' hnot]
theorem W_mark (f g:K[X]→ℂ) (A:K[X]) (ha:A≠0) (hs:Squarefree A) :
    W (fun p=>f p*g p) A = W f A*(∏p∈Score5Weighted.supp A,g p) := by
  unfold W
  have hn := (squarefree_iff_nodup_normalizedFactors ha).mp hs
  rw [Score5Weighted.supp,Finset.prod_eq_multiset_prod,Multiset.toFinset_val,hn.dedup]
  induction normalizedFactors A using Multiset.induction_on with
  | empty => simp
  | cons p l ih => simp only [Multiset.map_cons,Multiset.prod_cons,ih];ring
theorem atom_mark (ψ:K→ℂ) (f g:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w:K[X]) (v:K[X]×K[X]) (hv:v.1≠0) :
    atom ψ (fun p=>f p*g p) b a H r ds u c w v =
      atom ψ f b a H r ds u c w v * ∏p∈Score5Weighted.supp v.1,g p := by
  unfold atom;split_ifs
  · by_cases h:Squarefree v.1 ∧ dt v.1=ds
    · simp only [term,if_pos h,W_mark f g _ hv h.1];ring
    · simp [term,h]
  · simp
theorem atom_undo (ψ:K→ℂ) (f g:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w:K[X]) (v:K[X]×K[X]) (hv:v.1≠0) :
    (5:ℂ)^ds.card*atom ψ (Seat6Marks.marked 5 f g) b a H r ds u c w v =
      atom ψ f b a H r ds u c w v * ∏p∈Score5Weighted.supp v.1,g p := by
  rw [←atom_mark ψ f g b a H r ds u c w v hv]
  unfold atom;split_ifs
  · rw [←Seat6Marks.term_scale];congr 1;funext p;unfold Seat6Marks.marked;push_cast;ring
  · simp
theorem row_weight_factor (ψ:K→ℂ) (f g:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ)
    (u c w:K[X]) (k:Fin 4) (v:K[X]×K[X]) (hv:v.1.Monic) :
    DSWWeak.pick4 k (atom ψ f b a H r ds u c w v) * (∏ p∈Score5Weighted.supp v.1,g p) =
    (5:ℂ)^ds.card * DSWWeak.pick4 k (atom ψ (fun P=>f P*(if k.val<2 then g P else conj (g P))/5)
        b a H r ds u c w v) := by
  have hm (G:K[X]→ℂ) : Seat6Marks.marked 5 f G = (fun P=>f P*G P/5) := by
    funext P;unfold Seat6Marks.marked;norm_num
  have h5 : conj (5:ℂ) = 5 := map_natCast (starRingEnd ℂ) 5
  by_cases hs:k.val<2
  · simpa only [DSWWeak.pick4,hs,if_true,hm] using
      (atom_undo ψ f g b a H r ds u c w v hv.ne_zero).symm
  · have h:=congrArg (fun x:ℂ=>conj x) ((atom_undo ψ f (fun P=>conj (g P)) b a H r ds u c w v hv.ne_zero).symm)
    simpa [DSWWeak.pick4,hs,hm,h5] using h
end Seat6Gate
end
end
