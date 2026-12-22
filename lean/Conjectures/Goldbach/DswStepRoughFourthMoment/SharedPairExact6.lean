import Conjectures.Goldbach.DswStepRoughFourthMoment.LongMarkSelector6
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedAtoms3
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedPairAggregation4

section
-- SharedPairExact6
open Finset Polynomial UniqueFactorizationMonoid DSWWeak
open scoped Classical ComplexConjugate
noncomputable section
namespace SharedRecip3
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def liftMark (a:ℕ) (g:Score5Pool.pool (K:=K) a→ℂ) (P:K[X]) : ℂ :=
  if h:P∈Score5Pool.pool (K:=K) a then g ⟨P,h⟩ else 0
def rowF (a:ℕ) (f:K[X]→ℂ) (g:Score5Pool.pool (K:=K) a→ℂ) (k:Fin 4) (P:K[X]) : ℂ :=
  f P*(if k.val<2 then liftMark a g P else conj (liftMark a g P))/5
theorem rowF_bound (a:ℕ) (f:K[X]→ℂ) (g:Score5Pool.pool (K:=K) a→ℂ)
    (hf:∀P,‖f P‖≤1) (hg:∀p,‖g p‖=5) (k:Fin 4) (P:K[X]) : ‖rowF a f g k P‖≤1 := by
  have hb: ‖liftMark a g P‖≤5 := by unfold liftMark;split <;> simp [hg]
  unfold rowF
  have hcon:‖(if k.val<2 then liftMark a g P else conj (liftMark a g P))‖≤5 := by
    split <;> simpa using hb
  rw [norm_div,norm_mul]
  rw [show ‖(5:ℂ)‖=(5:ℝ) by norm_num]
  apply (div_le_iff₀ (by norm_num)).mpr
  exact mul_le_mul (hf P) hcon (norm_nonneg _) zero_le_one
lemma prod_labels6 (a H:ℕ) (v:K[X]×K[X]) (hv:v∈Seat6Partition.rows K a H)
  (g:Score5Pool.pool (K:=K) a→ℂ) :
  (∏q∈labels a v,g q)=∏q∈Score5Weighted.supp v.1,liftMark a g q := by
  have hsub:=Score5Pool.in_pool (mem_product.mp hv).1
  apply prod_bij (fun q _=>q.val)
  · intro q hq;simpa [labels] using hq
  · intro p _ q _ h;exact Subtype.ext h
  · intro p hp;exact ⟨⟨p,hsub hp⟩,by simpa [labels] using hp,rfl⟩
  · intro q _;simp [liftMark,q.property]
lemma pick_sum6 {V:Type*} (s:Finset V) (k:Fin 4) (F:V→ℂ) :
    (∑v∈s,pick4 k (F v))=pick4 k (∑v∈s,F v) := by
  by_cases h:k.val<2 <;> simp [pick4,h]
lemma atom_prod6 (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ)
    (o:Seat6Mixed.Obs K) (k:Fin 4) (v:K[X]×K[X]) (hv:v∈Seat6Partition.rows K a H)
    (g:Score5Pool.pool (K:=K) a→ℂ) :
    Aobs ψ f b a H r ds o k v * (∏p∈labels a v,g p) =
    (5:ℂ)^ds.card * Aobs ψ (rowF a f g k) b a H r ds o k v := by
  rw [prod_labels6 a H v hv]
  exact Seat6Gate.row_weight_factor ψ f (liftMark a g) b a H r ds o.1 o.2.1 o.2.2 k v
    (Mi.miff.mp (mem_product.mp hv).1).1
lemma row_norm6 (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
    (hds:ds.sum=a) (o:Seat6Mixed.Obs K) (ho:o∈Seat6Conclude.sample K r j) (i l k:Fin 4)
    (p:Score5Pool.pool (K:=K) a) (g:Score5Pool.pool (K:=K) a→ℂ) :
    ‖∑v∈Seat6Partition.rows K a H,
      if (k=i ∨ k=l) ∧ p∉labels a v then 0 else Aobs ψ f b a H r ds o k v*∏q∈labels a v,g q‖ =
    (5:ℝ)^ds.card * (if k=i ∨ k=l then ‖Score4DSW.markedRow ψ (rowF a f g k) b a H p.val.natDegree ds p.val o.1 o.2.1 o.2.2‖
      else ‖Seat6Mixed.valR ψ b a H r ds (rowF a f g k) o‖) := by
  let A := fun v => DSWSharedReal.atom ψ (rowF a f g k) b a H r ds o.1 o.2.1 o.2.2 v
  have normPick (z:ℂ) : ‖pick4 k z‖=‖z‖ := by by_cases h:k.val<2 <;> simp [pick4,h]
  have liftSum (s:Finset (K[X]×K[X])) :
     (∑v∈s,(5:ℂ)^ds.card * Aobs ψ (rowF a f g k) b a H r ds o k v) =
     (5:ℂ)^ds.card * pick4 k (∑v∈s,A v) := by
       rw [←mul_sum];exact congrArg ((5:ℂ)^ds.card * ·) (pick_sum6 s k A)
  by_cases hk:k=i ∨ k=l
  · obtain ⟨B,hB,hp⟩:=mem_biUnion.mp p.property
    have hfac := (Polynomial.mem_normalizedFactors_iff (Mi.miff.mp hB).1.ne_zero).mp (Multiset.mem_toFinset.mp hp)
    have hval:=Seat6Gate.marked_atom_exact ψ (rowF a f g k) b a H r ds o.1 o.2.1 o.2.2 p.val
        (Seat6Conclude.c_mem ho) hfac.2.1 hfac.1 hds
    simp only [hk,true_and,ite_true]
    have eq:(∑v∈Seat6Partition.rows K a H,if p∉labels a v then 0 else Aobs ψ f b a H r ds o k v*∏q∈labels a v,g q) =
      ∑v∈(Seat6Partition.rows K a H).filter (fun v=>p.val∈Score5Weighted.supp v.1),
        (5:ℂ)^ds.card*Aobs ψ (rowF a f g k) b a H r ds o k v := by
      rw [sum_filter];apply sum_congr rfl;intro v hv
      by_cases hm:p.val∈Score5Weighted.supp v.1
      · simpa [labels,hm] using atom_prod6 ψ f b a H r ds o k v hv g
      · simp [labels,hm]
    rw [eq,liftSum,show (∑v∈(Seat6Partition.rows K a H).filter (fun v=>p.val∈Score5Weighted.supp v.1),A v)=_ from hval,norm_mul,norm_pow,normPick]
    norm_num
  · simp only [hk,false_and,ite_false]
    rw [sum_congr rfl (fun v hv=>atom_prod6 ψ f b a H r ds o k v hv g),liftSum]
    rw [show (∑v∈Seat6Partition.rows K a H,A v)=_ from Seat6Gate.atom_sum ψ (rowF a f g k) b a H r ds o.1 o.2.1 o.2.2,norm_mul,norm_pow,normPick]
    norm_num
theorem pairValue_norm (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ)
    (hds:ds.sum=a) (o:Seat6Mixed.Obs K) (ho:o∈Seat6Conclude.sample K r j) (i l:Fin 4)
    (p:Score5Pool.pool (K:=K) a) (g:Score5Pool.pool (K:=K) a→ℂ) :
   ‖pairValue ψ f b a H r ds o i l p g‖ = (5:ℝ)^(4*ds.card)*Score4DSW.pairNorm ψ b a H p.val.natDegree r ds (rowF a f g) i l p.val o := by
  unfold pairValue pairRow Score4DSW.pairNorm
  rw [norm_prod]
  simp_rw [row_norm6 ψ f b a H r j ds hds o ho i l _ p g]
  rw [prod_mul_distrib];simp [←pow_mul,Nat.mul_comm]
end SharedRecip3
end
end
