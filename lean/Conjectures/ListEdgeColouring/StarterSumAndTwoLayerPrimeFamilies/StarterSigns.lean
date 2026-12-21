import Conjectures.ListEdgeColouring.StarterSumAndTwoLayerPrimeFamilies.StarterDefinitions
import Conjectures.ListEdgeColouring.PfaffianCrossingBridgeAndTwinObstruction

open scoped Classical BigOperators
open Finset

namespace StarterResearch

theorem count_cut_odd_sign
    {V E : Type} {n : ℕ} {g : E → Sym2 V} {S M : Finset E}
    {o : Fin n ↪ V} (hl : LecCross.Loop g) (ho : univ.map o = LecCross.Act g S)
    (hm : LecCross.PM g S M) (π : Equiv.Perm (Fin n)) (B : Finset (Fin n))
    (hInv : ∀ e∈M, LecCross.Inv g o π e ↔ ((LecCross.bnd g o e) ∩ B).card = 1) :
    LecCross.σ g o π M = (-1 : ℤ)^B.card := by
  have hPart := LecCross.pm_bd hm ho
  have hD : Set.PairwiseDisjoint (↑M : Set E) (fun e => LecCross.bnd g o e ∩ B) := by
    intro e he f hf hne
    exact (hPart.2 he hf hne).mono (inter_subset_left) (inter_subset_left)
  have hu : M.biUnion (fun e => LecCross.bnd g o e ∩ B) = B := by
    ext v
    constructor
    · intro h
      obtain ⟨e,he,hev⟩ := mem_biUnion.mp h
      exact (mem_inter.mp hev).2
    · intro hv
      have hr : v ∈ M.biUnion (LecCross.bnd g o) := by
        rw [hPart.1]
        exact mem_univ _
      obtain ⟨e,he,hev⟩ := mem_biUnion.mp hr
      exact mem_biUnion.mpr ⟨e,he,mem_inter.mpr ⟨hev,hv⟩⟩
  rw [LecCross.σ_prod,← hu,Finset.card_biUnion hD,← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun e he => ?_
  obtain ⟨i,j,hij,hijg⟩ := LecCross.bd hl ho (hm.1 he)
  have hh : ((LecCross.bnd g o e) ∩ B).card ≤ 2 := by
    calc
      _ ≤ (LecCross.bnd g o e).card := Finset.card_le_card inter_subset_left
      _ = 2 := by rw [LecCross.bd_pair hijg]; simp [hij.ne]
  rw [show (if LecCross.Inv g o π e then (-1 : ℤ) else 1) =
      if ((LecCross.bnd g o e) ∩ B).card = 1 then -1 else 1 by simp only [hInv e he]]
  generalize htag : ((LecCross.bnd g o e) ∩ B).card = z at hh ⊢
  interval_cases z <;> norm_num

theorem sign_of_odd_order {α : Type} [DecidableEq α] [Fintype α]
    (π : Equiv.Perm α) {p : ℕ} (ho : Odd p) (hPow : π^p=1) :
    (Equiv.Perm.sign π : ℤ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h
  · simp [h]
  · have hg := congrArg Equiv.Perm.sign hPow
    rw [map_pow,map_one,h] at hg
    rw [Odd.neg_one_pow ho] at hg
    exact False.elim (by norm_num at hg)

def rotationCut (p t : ℕ) : Finset (Fin (p+1)) :=
  (univ : Finset (Fin (p+1))).filter fun i => p-t ≤ i.val ∧ i.val<p

theorem rotationCut_card (p t : ℕ) (ht : t ≤ p) :
    (rotationCut p t).card = t := by
  have h : (rotationCut p t).map Fin.valEmbedding = Finset.Ico (p-t) p := by
    ext k
    simp only [rotationCut,mem_map,mem_filter,mem_univ,true_and,Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · intro hk
      exact ⟨⟨k,by omega⟩,hk,rfl⟩
  rw [← card_map Fin.valEmbedding,h,Nat.card_Ico]
  omega

theorem rotate_inv_iff (p t : ℕ) (ht : t < p)
    (π : Equiv.Perm (Fin (p+1)))
    (hπ : ∀ i, (π i).val = if i.val < p then (i.val+t) % p else i.val)
    {i j : Fin (p+1)} (hij : i < j) (hInf : j.val=p → i.val+t<p) :
    π j < π i ↔ ({i,j} ∩ rotationCut p t).card = 1 := by
  have hi : i.val<p := by have := j.isLt; exact Nat.lt_of_lt_of_le hij (by omega)
  have hb (a : Fin (p+1)) : a ∈ rotationCut p t ↔ p-t ≤ a.val ∧ a.val<p := by simp [rotationCut]
  have hb' (a : Fin (p+1)) : a ∈ rotationCut p t ↔ p ≤ a.val+t ∧ a.val<p := by
    rw [hb]
    omega
  have hmod (k : ℕ) (hk : k<p) : (k+t) % p = if k+t<p then k+t else k+t-p := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ k+t)]
      exact Nat.mod_eq_of_lt (by omega)
  have hn : i ≠ j := hij.ne
  change (π j).val < (π i).val ↔ _
  rw [hπ j,hπ i,if_pos hi,hmod _ hi]
  by_cases hj : j.val<p
  · have hh : i.val<j.val := hij
    rw [if_pos hj,hmod _ hj]
    by_cases hI : i.val+t<p <;> by_cases hJ : j.val+t<p
    · have hiB : i ∉ rotationCut p t := fun h => by have := (hb' i).mp h; omega
      have hjB : j ∉ rotationCut p t := fun h => by have := (hb' j).mp h; omega
      simp [hI,hJ,hiB,hjB]
      omega
    · have hiB : i ∉ rotationCut p t := fun h => by have := (hb' i).mp h; omega
      have hjB : j ∈ rotationCut p t := (hb' j).mpr ⟨by omega,hj⟩
      simp [hI,hJ,hiB,hjB]
      omega
    · omega
    · have hiB : i ∈ rotationCut p t := (hb' i).mpr ⟨by omega,hi⟩
      have hjB : j ∈ rotationCut p t := (hb' j).mpr ⟨by omega,hj⟩
      simp [hI,hJ,hiB,hjB,hn]
      omega
  · have hv : j.val=p := by have := j.isLt; omega
    have hI := hInf hv
    have hiB : i ∉ rotationCut p t := fun h => by have := (hb' i).mp h; omega
    have hjB : j ∉ rotationCut p t := fun h => hj ((hb' j).mp h).2
    simp [hj,hI,hiB,hjB,hv]
    omega

theorem sign_single_rotation
    {V E : Type} (p t : ℕ) (ht : t<p)
    {g : E → Sym2 V} {S M : Finset E} {o : Fin (p+1) ↪ V}
    (hl : LecCross.Loop g) (ho : univ.map o = LecCross.Act g S) (hm : LecCross.PM g S M)
    (π : Equiv.Perm (Fin (p+1)))
    (hπ : ∀ i, (π i).val = if i.val < p then (i.val+t) % p else i.val)
    (hSign : (Equiv.Perm.sign π : ℤ) = 1)
    (hInf : ∀ e ∈ M, ∀ i j : Fin (p+1), i<j → j.val=p →
      g e=s(o i,o j) → i.val=0) :
    LecCross.MS g (π⁻¹.toEmbedding.trans o) M = (-1 : ℤ)^t * LecCross.MS g o M := by
  have hInv (e : E) (he : e∈M) :
      LecCross.Inv g o π e ↔ (LecCross.bnd g o e ∩ rotationCut p t).card = 1 := by
    obtain ⟨i,j,hij,hE⟩ := LecCross.bd hl ho (hm.1 he)
    rw [LecCross.bd_pair hE,← rotate_inv_iff p t ht π hπ hij
      (fun hj => by rw [hInf e he i j hij hj hE,zero_add]; exact ht)]
    exact LecCross.inv_eq g o π hij hE
  rw [LecCross.ms_move hl ho π hm,hSign,one_mul,
    count_cut_odd_sign hl ho hm π (rotationCut p t) hInv,rotationCut_card p t ht.le]

theorem powerset_filter_map_card {α β : Type*} (S : Finset α) (e : α ↪ β) (k : ℕ)
    (F : Finset β → Prop) (G : Finset α → Prop) [DecidablePred F] [DecidablePred G]
    (h : ∀ P, F (P.map e) ↔ G P) :
    (((S.map e).powersetCard k).filter F).card = ((S.powersetCard k).filter G).card := by
  rw [Finset.powersetCard_map,Finset.filter_map,Finset.card_map]
  exact congrArg Finset.card (Finset.filter_congr fun P _ => h P)

theorem matching_sign_transport_cross {E V : Type} {n : ℕ}
    (g : E → Sym2 V) (o o' : Fin n ↪ V) (M : Finset E) (e : E ↪ E)
    (h : ∀ P, LecCross.Cross g o (P.map e) ↔ LecCross.Cross g o' P) :
    LecCross.MS g o (M.map e) = LecCross.MS g o' M := by
  unfold LecCross.MS
  exact congrArg (fun z : ℕ => (-1 : ℤ)^z)
    (powerset_filter_map_card M e 2 (LecCross.Cross g o) (LecCross.Cross g o') h)

theorem matching_sign_count_chart {X E V : Type} {n : ℕ}
    (g : E → Sym2 V) (o : Fin n ↪ V) (S : Finset X) (e : X ↪ E)
    (G : Finset X → Prop) [DecidablePred G]
    (h : ∀ P, LecCross.Cross g o (P.map e) ↔ G P) :
    LecCross.MS g o (S.map e) = (-1 : ℤ)^((S.powersetCard 2).filter G).card := by
  unfold LecCross.MS
  exact congrArg (fun z : ℕ => (-1 : ℤ)^z)
    (powerset_filter_map_card S e 2 (LecCross.Cross g o) G h)


end StarterResearch
