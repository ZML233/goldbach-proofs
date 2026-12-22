import Conjectures.Goldbach.DswStepRoughFourthMoment.OneFrequency
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedExpansion3
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedFinalData

section
-- SharedAtoms3
open Finset Polynomial UniqueFactorizationMonoid DSWWeak
open scoped Classical ComplexConjugate
noncomputable section
namespace SharedRecip3
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 650000 in
def labels (a:ℕ) (v:K[X]×K[X]):Finset (Score5Pool.pool (K:=K) a) :=
  (Score5Weighted.supp v.1).subtype (·∈Score5Pool.pool (K:=K) a)
set_option maxHeartbeats 650000 in
def Aobs (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (o:Seat6Mixed.Obs K)
    (k:Fin 4) (v:K[X]×K[X]):ℂ :=
  pick4 k (DSWSharedReal.atom ψ f b a H r ds o.1 o.2.1 o.2.2 v)
set_option maxHeartbeats 650000 in
def pairValue (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (o:Seat6Mixed.Obs K)
    (i l:Fin 4) (p:Score5Pool.pool (K:=K) a) (g:Score5Pool.pool (K:=K) a→ℂ) : ℂ :=
  pairRow (Seat6Partition.rows K a H) (labels a) (Aobs ψ f b a H r ds o) i l p g
set_option maxHeartbeats 650000 in
theorem active_card (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (o:Seat6Mixed.Obs K)
    (x:Rows K) (ha:(∏k:Fin 4,Aobs ψ f b a H r ds o k (x k))≠0) (i:Fin 4):
    (labels a (x i)).card≤ds.card := by
  have hi:Aobs ψ f b a H r ds o i (x i)≠0:=fun h=>ha (prod_eq_zero (mem_univ _) h)
  have ht:Seat6PrimitiveRow.dt (x i).1=ds:=by
    by_contra hn
    apply hi
    simp [Aobs,pick4,DSWSharedReal.atom,Seat6PrimitiveRow.term,hn]
  rw [←ht,Seat6PrimitiveRow.dt,Multiset.card_map]
  unfold labels Score5Weighted.supp
  rw [card_subtype];exact (card_filter_le ..).trans (Multiset.toFinset_card_le _)
set_option maxHeartbeats 650000 in
theorem true_class (a H:ℕ) (x:Rows K) (hx:x∈Score5Mark.allRows K a H) :
    Score5Markers.distinctRows (fun i=>labels a (x i)) ↔ DSWSharedReal.pairwise x := by
  let S:=fun i:Fin 4=>Score5Weighted.supp (x i).1
  have hm(i:Fin 4): (x i).1∈Mi.M K a := (mem_product.mp (Fintype.mem_piFinset.mp hx i)).1
  exact (Score5Pool.restrict_iff (Score5Pool.pool (K:=K) a) S (fun i=>Score5Pool.in_pool (hm i))).trans
      (Score5Pool.dis_eq (fun i=>(x i).1) (fun i=>(Mi.miff.mp (hm i)).1.ne_zero))

end SharedRecip3
end
end
