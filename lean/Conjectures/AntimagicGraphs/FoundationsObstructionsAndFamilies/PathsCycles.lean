import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.Defs
import Conjectures.AntimagicGraphs.FoundationsObstructionsAndFamilies.Arithmetic

namespace AntimagicResearch
open SimpleGraph Finset

theorem oddEven_bijOn (m : ℕ) :
    Set.BijOn (fun i : Fin m => oddEvenLabel m i) Set.univ (Set.Icc 1 m) := by
  refine ⟨?_,?_,?_⟩
  · intro i _
    exact ⟨oddEven_pos i.isLt,oddEven_le i.isLt⟩
  · intro i _ j _ h
    exact Fin.ext (oddEven_inj i.isLt j.isLt h)
  · intro x hx
    have lo := hx.1
    have hi := hx.2
    let y : Fin m := ⟨x-1,by omega⟩
    obtain ⟨i,hi⟩ := (labelPerm_bijective m).2 y
    have he := congrArg (fun k : Fin m => k.val+1) hi
    rw [labelPerm_val] at he
    exact ⟨i,Set.mem_univ _,by simpa only [y,Nat.sub_add_cancel lo] using he⟩

def pathEdge (m : ℕ) (i : Fin m) : (pathGraph (m+1)).edgeSet :=
  ⟨s(i.castSucc,i.succ),pathGraph_adj.mpr (Or.inl rfl)⟩

theorem pathEdge_inj (m : ℕ) : Function.Injective (pathEdge m) := by
  intro i j eq
  have h : s(i.castSucc,i.succ) = s(j.castSucc,j.succ) := congrArg Subtype.val eq
  rcases Sym2.eq_iff.mp h with h|h
  · exact Fin.ext (congrArg (fun x : Fin (m+1) => x.val) h.1)
  · have h1 := congrArg Fin.val h.1
    have h2 := congrArg Fin.val h.2
    change i.val=j.val+1 at h1
    change i.val+1=j.val at h2
    omega

theorem pathEdge_surj (m : ℕ) : Function.Surjective (pathEdge m) := by
  rintro ⟨⟨x,y⟩,h⟩
  have had : (pathGraph (m+1)).Adj x y := h
  rcases pathGraph_adj.mp had with a|a
  · have hx := x.isLt
    have hy := y.isLt
    let i : Fin m := ⟨x.val,by omega⟩
    have e1 : i.castSucc=x := Fin.ext rfl
    have e2 : i.succ=y := Fin.ext a
    exact ⟨i,Subtype.ext (by change s(i.castSucc,i.succ)=s(x,y); rw [e1,e2])⟩
  · have hx := x.isLt
    have hy := y.isLt
    let i : Fin m := ⟨y.val,by omega⟩
    have e1 : i.castSucc=y := Fin.ext rfl
    have e2 : i.succ=x := Fin.ext a
    exact ⟨i,Subtype.ext (by change s(i.castSucc,i.succ)=s(x,y); rw [e1,e2,Sym2.eq_swap])⟩

noncomputable def pathIndex (m : ℕ) : Fin m ≃ (pathGraph (m+1)).edgeSet :=
  Equiv.ofBijective (pathEdge m) ⟨pathEdge_inj m,pathEdge_surj m⟩

theorem pathInc (m : ℕ) (v : Fin (m+1)) (i : Fin m) :
    v ∈ (pathIndex m i).val ↔ v.val=i.val ∨ v.val=i.val+1 := by
  change v ∈ s(i.castSucc,i.succ) ↔ _
  simp only [Sym2.mem_iff,Fin.ext_iff,Fin.val_castSucc,Fin.val_succ]

theorem path_index_sum (m : ℕ) (hm : 2 ≤ m) (v : Fin (m+1)) :
    (∑ i ∈ Finset.univ.filter (fun i => v ∈ (pathIndex m i).val), oddEvenLabel m i) =
      pathSum m v := by
  have hv := v.isLt
  by_cases h0 : v.val=0
  · let i : Fin m := ⟨0,by omega⟩
    have hs : Finset.univ.filter (fun i => v ∈ (pathIndex m i).val) = {i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,pathInc,Fin.ext_iff]
      change (v.val=j.val ∨ v.val=j.val+1) ↔ j.val=0
      omega
    simp only [hs,Finset.sum_singleton,pathSum,h0,ite_eq_left]
    exact oddEven_first (by omega)
  by_cases hend : v.val=m
  · let i : Fin m := ⟨m-1,by omega⟩
    have hs : Finset.univ.filter (fun i => v ∈ (pathIndex m i).val) = {i} := by
      ext j
      have hj := j.isLt
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,pathInc,Fin.ext_iff]
      change (v.val=j.val ∨ v.val=j.val+1) ↔ j.val=m-1
      omega
    rw [hs,Finset.sum_singleton,pathSum,ite_eq_right h0,ite_eq_left hend]
    exact oddEven_last hm
  let i : Fin m := ⟨v.val-1,by omega⟩
  let j : Fin m := ⟨v.val,by omega⟩
  have hij : i≠j := by
    intro h
    have he := congrArg Fin.val h
    change v.val-1=v.val at he
    omega
  have hs : Finset.univ.filter (fun i => v ∈ (pathIndex m i).val) = {i,j} := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,
      pathInc,Fin.ext_iff]
    change (v.val=k.val ∨ v.val=k.val+1) ↔ k.val=v.val-1 ∨ k.val=v.val
    omega
  rw [hs,Finset.sum_pair hij,pathSum,ite_eq_right h0,ite_eq_right hend]
  rfl

theorem path_antimagic (n : ℕ) (hn : 3 ≤ n) : IsAntimagic (pathGraph n) := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  refine isAntimagic_of_indexed (pathIndex m) _ (oddEven_bijOn m) ?_
  intro x y eq
  change (∑ i ∈ Finset.univ.filter (fun i => x ∈ (pathIndex m i).val), oddEvenLabel m i) =
    (∑ i ∈ Finset.univ.filter (fun i => y ∈ (pathIndex m i).val), oddEvenLabel m i) at eq
  rw [path_index_sum m (by omega),path_index_sum m (by omega)] at eq
  have hx := x.isLt
  have hy := y.isLt
  exact Fin.ext (pathSum_inj (by omega) (by omega) eq)

theorem cycle_adj_next {m : ℕ} {x y : Fin (m+3)} :
    (cycleGraph (m+3)).Adj x y ↔ x+1=y ∨ y+1=x := by
  rw [cycleGraph_adj,sub_eq_iff_eq_add',sub_eq_iff_eq_add']
  tauto

def cycleEdge (m : ℕ) (i : Fin (m+3)) : (cycleGraph (m+3)).edgeSet :=
  ⟨s(i,i+1),cycle_adj_next.mpr (Or.inl rfl)⟩

theorem cycleEdge_inj (m : ℕ) : Function.Injective (cycleEdge m) := by
  intro i j eq
  have h : s(i,i+1) = s(j,j+1) := congrArg Subtype.val eq
  rcases Sym2.eq_iff.mp h with h|⟨h1,h2⟩
  · exact h.1
  · have he : i = i + (1+1) := by calc
      i = j+1 := h1
      _ = (i+1)+1 := congrArg (·+1) h2.symm
      _ = i+(1+1) := add_assoc _ _ _
    have hf : (0 : Fin (m+3)) = 1+1 := add_left_cancel ((add_zero i).trans he)
    have hv : (0:ℕ) = 2 := by
      simpa [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < m+3)] using congrArg Fin.val hf
    omega

theorem cycleEdge_surj (m : ℕ) : Function.Surjective (cycleEdge m) := by
  rintro ⟨⟨x,y⟩,h⟩
  have had : (cycleGraph (m+3)).Adj x y := h
  rcases cycle_adj_next.mp had with a|a
  · exact ⟨x,Subtype.ext (by change s(x,x+1)=s(x,y); rw [a])⟩
  · exact ⟨y,Subtype.ext (by change s(y,y+1)=s(x,y); rw [a,Sym2.eq_swap])⟩

noncomputable def cycleIndex (m : ℕ) : Fin (m+3) ≃ (cycleGraph (m+3)).edgeSet :=
  Equiv.ofBijective (cycleEdge m) ⟨cycleEdge_inj m,cycleEdge_surj m⟩

theorem cycleInc (m : ℕ) (v i : Fin (m+3)) :
    v ∈ (cycleIndex m i).val ↔ i=v-1 ∨ i=v := by
  change v ∈ s(i,i+1) ↔ _
  rw [Sym2.mem_iff,eq_sub_iff_add_eq]
  tauto

theorem cycle_index_sum (m : ℕ) (v : Fin (m+3)) :
    (∑ i ∈ Finset.univ.filter (fun i => v ∈ (cycleIndex m i).val), oddEvenLabel (m+3) i) =
      cycleSum (m+3) v := by
  have hs : Finset.univ.filter (fun i => v ∈ (cycleIndex m i).val) = {v-1,v} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,cycleInc,
      Finset.mem_insert,Finset.mem_singleton]
  have hn : v-1≠v := by
    intro h
    have h' := eq_sub_iff_add_eq.mp h.symm
    have hh : (1 : Fin (m+3)) = 0 := add_left_cancel (h'.trans (add_zero v).symm)
    have hv := congrArg (fun i : Fin (m+3) => i.val) hh
    simp at hv
  rw [hs, Finset.sum_pair hn]
  by_cases h0 : v=0
  · subst v
    have hl : ((0:Fin (m+3))-1).val = m+3-1 := by
      simp
    simp only [Fin.val_zero,cycleSum,ite_eq_left]
    rw [hl,oddEven_last (by omega),oddEven_first (by omega)]
  · have hv : v.val≠0 := fun he => h0 (Fin.ext he)
    rw [Fin.val_sub_one_of_ne_zero h0,cycleSum,ite_eq_right hv]
    rfl

theorem cycle_antimagic (n : ℕ) (hn : 3 ≤ n) : IsAntimagic (cycleGraph n) := by
  obtain ⟨m,rfl⟩ : ∃ m,n=m+3 := ⟨n-3,by omega⟩
  refine isAntimagic_of_indexed (cycleIndex m) _ (oddEven_bijOn _) ?_
  intro x y eq
  change (∑ i ∈ Finset.univ.filter (fun i => x ∈ (cycleIndex m i).val), oddEvenLabel (m+3) i) =
    (∑ i ∈ Finset.univ.filter (fun i => y ∈ (cycleIndex m i).val), oddEvenLabel (m+3) i) at eq
  rw [cycle_index_sum,cycle_index_sum] at eq
  exact Fin.ext (cycleSum_inj (by omega) x.isLt y.isLt eq)

end AntimagicResearch
