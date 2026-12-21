import Conjectures.AntimagicGraphs.RegularGraphsComplete.LinkChain

namespace AntimagicResearch.RegularEven

open Finset
variable {X Y : Type*} [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (R : X → Y → Prop) [DecidableRel R]
variable {S : Finset X} (F : LinkPack R S) {x : X} {a : Y}

omit [DecidableEq X] in
private theorem memN {T : Finset X} {y : Y} :
    y ∈ neighborUnion R T ↔ ∃ u∈T, R u y := by simp [neighborUnion,leftNeighbors]

omit [DecidableEq X] in
private theorem zeroN {T : Finset X} {y : Y} (h : load R T y = 0) :
    y ∉ neighborUnion R T := by
  intro hy
  obtain ⟨u,hu,hr⟩ := (memN R).mp hy
  exact (card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,hr⟩⟩).ne' h

private theorem keepN {T : Finset X} {x t : X} {y : Y} (_ht : t ∈ T)
    (hh : 2 ≤ load R T y) : y ∈ neighborUnion R (insert x (T.erase t)) := by
  let A := T.filter (fun v=>R v y)
  have hl : 2 ≤ A.card := hh
  have nz : (A.erase t).Nonempty := by
    by_cases ha : t ∈ A
    · apply Finset.card_pos.mp
      rw [card_erase_of_mem ha]
      omega
    · rw [erase_eq_of_notMem ha]
      exact Finset.card_pos.mp (by omega)
  obtain ⟨u,hu⟩ := nz
  have he := mem_erase.mp hu
  have hf := mem_filter.mp he.2
  exact (memN R).mpr ⟨u, mem_insert_of_mem (mem_erase.mpr ⟨he.1,hf.1⟩),hf.2⟩

private theorem unchanged_on_insert {T : Finset X} {x : X} :
    neighborUnion R T ⊆ neighborUnion R (insert x T) := by
  intro z hz
  obtain ⟨u,hu,hr⟩ := (memN R).mp hz
  exact (memN R).mpr ⟨u,mem_insert_of_mem hu,hr⟩

omit [DecidableEq X] in
private theorem support_increase {T U : Finset X} {y : Y}
    (hs : neighborUnion R T ⊆ neighborUnion R U)
    (hg : y ∈ neighborUnion R U) (hn : y ∉ neighborUnion R T) :
    (neighborUnion R T).card < (neighborUnion R U).card :=
  card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,fun e=>hn (e.symm ▸ hg)⟩)

/-- For an extremal family, the last center on an alternating chain
has a private opposite endpoint and no neighbor of current load ≥3.
The secondary extremum is the convex excess over load two. -/
theorem last_slot_profile [Fintype X] (hx : x∉S) (ha : load R S a=0) (hxa : R x a)
    (hsp : ∀ y, R x y → load R S y ≤ 1)
    (hMax : ∀ T, LinkPack R T → (neighborUnion R T).card ≤ (neighborUnion R S).card)
    (hMin : ∀ T, LinkPack R T → (neighborUnion R T).card = (neighborUnion R S).card →
      excess R S ≤ excess R T)
    {n : ℕ} (C : LinkChain F x n) :
    let j := C.slot (Fin.last n)
    load R S (F.endpoints (j.1,!j.2)) = 1 ∧
    ∀ y, R j.1.val y → load R S y ≤ 2 := by
  classical
  let j := C.slot (Fin.last n)
  let t := j.1.val
  let b := F.endpoints (j.1,!j.2)
  let T := insert x (S.erase t)
  have ht : t ∈ S := j.1.prop
  have haN : a ∉ neighborUnion R S := zeroN R ha
  have haF : a ∉ Set.range F.endpoints := fun ⟨i,hi⟩=>
    haN ((memN R).mpr ⟨i.1.val,i.1.prop,hi ▸ F.adjacent i⟩)
  obtain ⟨FT⟩ := C.exchange_last F x haF hxa
  have aT : a ∈ neighborUnion R T := (memN R).mpr ⟨x,mem_insert_self _ _,hxa⟩
  have aI : a ∈ neighborUnion R (insert x S) := (memN R).mpr ⟨x,mem_insert_self _ _,hxa⟩
  have everyOwner (z : Y) (hz : R t z) : z ∈ Set.range F.endpoints := by
    by_contra h
    have haz : a≠z := fun he=>haN ((memN R).mpr ⟨t,ht,he.symm ▸ hz⟩)
    obtain ⟨FI⟩ := C.extend_free F x haF h haz hxa hz
    exact (support_increase R (unchanged_on_insert R) aI haN).not_ge (hMax _ FI)
  have entryKept : F.endpoints j ∈ neighborUnion R T := by
    unfold j
    cases n with
    | zero =>
      exact (memN R).mpr ⟨x,mem_insert_self _ _,C.start⟩
    | succ n =>
      let i := Fin.last n
      have hprev := C.hop i
      have hn : (C.slot i.castSucc).1.val ≠ (C.slot (Fin.last (n+1))).1.val := by
        intro h
        exact (Fin.castSucc_lt_last i).ne (C.distinct (Subtype.ext h))
      have hi : (C.slot i.castSucc).1.val∈T := by
        exact mem_insert_of_mem (mem_erase.mpr ⟨hn,(C.slot i.castSucc).1.prop⟩)
      exact (memN R).mpr ⟨(C.slot i.castSucc).1.val,hi,hprev⟩
  have onlyLose (z : Y) (hz : z ∈ neighborUnion R S) (hne : z≠b) :
      z ∈ neighborUnion R T := by
    obtain ⟨u,hu,hr⟩ := (memN R).mp hz
    by_cases e : u=t
    · have hr' : R t z := e ▸ hr
      obtain ⟨i,hi⟩ := everyOwner z hr'
      by_cases hf : i.1.val=t
      · have he : i.1=j.1 := Subtype.ext hf
        have hb : i.2=j.2 ∨ i.2= !j.2 := by
          cases i.2 <;> cases j.2 <;> simp
        rcases hb with hb|hb
        · have h : F.endpoints j=z := (congrArg F.endpoints (Prod.ext he hb)).symm.trans hi
          exact h ▸ entryKept
        · have hslot : i = (j.1,!j.2) := Prod.ext he hb
          have h : b=z := (congrArg (fun i : S × Bool=>F.endpoints i) hslot).symm.trans hi
          exact False.elim (hne h.symm)
      · exact (memN R).mpr ⟨i.1.val,mem_insert_of_mem (mem_erase.mpr ⟨hf,i.1.prop⟩),
          hi ▸ F.adjacent i⟩
    · exact (memN R).mpr ⟨u,mem_insert_of_mem (mem_erase.mpr ⟨e,hu⟩),hr⟩
  have bS : b ∈ neighborUnion R S :=
    (memN R).mpr ⟨t,ht,F.adjacent (j.1,!j.2)⟩
  have hkeep : (neighborUnion R S).erase b ⊆ (neighborUnion R T).erase a := by
    intro y hy
    have hp := mem_erase.mp hy
    exact mem_erase.mpr ⟨fun e=> haN (e ▸ hp.2),onlyLose y hp.2 hp.1⟩
  have hcard := card_le_card hkeep
  rw [card_erase_of_mem bS,card_erase_of_mem aT] at hcard
  have hmax := hMax T FT
  have heq : (neighborUnion R T).card = (neighborUnion R S).card := by
    apply Nat.le_antisymm hmax
    have hposT : 0 < (neighborUnion R T).card := card_pos.mpr ⟨a,aT⟩
    have aux (c d : ℕ) (hd : 0<d) (he : c-1 ≤ d-1) : c≤d := by omega
    exact aux _ _ hposT hcard
  have hb : load R S b = 1 := by
    by_contra hh
    have hp : 0 < load R S b := by
      apply card_pos.mpr
      exact ⟨t,mem_filter.mpr ⟨ht,F.adjacent (j.1,!j.2)⟩⟩
    have hbn : b∈neighborUnion R T := keepN R ht (by omega)
    have hsub : neighborUnion R S ⊆ neighborUnion R T := fun z hz=>
      if h : z=b then h.symm ▸ hbn else onlyLose z hz h
    exact (support_increase R hsub aT haN).not_ge hmax
  refine ⟨hb,?_⟩
  intro z hz
  by_contra hh
  exact (excess_exchange R S hx ht hsp hz (by omega)).not_ge (hMin T FT heq)

end AntimagicResearch.RegularEven
