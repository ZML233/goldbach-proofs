import Mathlib

namespace AntimagicResearch.RegularEven

open Finset
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (R : X → Y → Prop) [DecidableRel R]

def load (S : Finset X) (y : Y) : ℕ := (S.filter (fun x=>R x y)).card

def excess (S : Finset X) : ℕ := ∑ y : Y, (load R S y - 2)

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
private theorem load_erase (S : Finset X) (t : X) (ht : t ∈ S) (y : Y) :
    load R (S.erase t) y = load R S y - (if R t y then 1 else 0) := by
  unfold load
  by_cases h : R t y
  · have ht' : t ∈ S.filter (fun x=>R x y) := mem_filter.mpr ⟨ht,h⟩
    rw [ite_eq_left h,←card_erase_of_mem ht']
    congr 1
    ext x
    simp only [mem_filter,mem_erase]
    tauto
  · have he : (S.erase t).filter (fun x=>R x y) = S.filter (fun x=>R x y) := by
      ext x
      simp only [mem_filter,mem_erase]
      constructor
      · rintro ⟨⟨_,hs⟩,hr⟩; exact ⟨hs,hr⟩
      · rintro ⟨hs,hr⟩; exact ⟨⟨fun e=>h (e ▸ hr),hs⟩,hr⟩
    simp [he,h]

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
private theorem load_insert (S : Finset X) (t : X) (ht : t ∉ S) (y : Y) :
    load R (insert t S) y = load R S y + (if R t y then 1 else 0) := by
  unfold load
  by_cases h : R t y <;> simp [filter_insert,h,card_insert_of_notMem,ht]

/-- Secondary extremum for the alternating-link argument: inserting a
previously uncovered left vertex whose right neighbors have load at most one
costs no excess, while removing any left vertex from a crowded right
neighbor strictly decreases it. -/
theorem excess_exchange (S : Finset X) {x t : X} (hx : x ∉ S) (ht : t ∈ S)
    (hsparse : ∀ y, R x y → load R S y ≤ 1)
    {z : Y} (hz : R t z) (hbig : 3 ≤ load R S z) :
    excess R (insert x (S.erase t)) < excess R S := by
  have hxt : x ∉ S.erase t := fun h=>hx (mem_erase.mp h).2
  have hmono (y : Y) : (load R (insert x (S.erase t)) y - 2) ≤ (load R S y - 2) := by
    rw [load_insert R _ _ hxt,load_erase R _ _ ht]
    by_cases h : R x y
    · rw [ite_eq_left h]
      have h := hsparse y h
      omega
    · rw [ite_eq_right h,Nat.add_zero]
      omega
  have hn : ¬R x z := fun h=> by have hh := hsparse z h; omega
  have hstrict : (load R (insert x (S.erase t)) z - 2) < (load R S z - 2) := by
    rw [load_insert R _ _ hxt,load_erase R _ _ ht,ite_eq_left hz,ite_eq_right hn]
    omega
  exact Finset.sum_lt_sum (fun y _=>hmono y) ⟨z,mem_univ _,hstrict⟩

def leftNeighbors (x : X) : Finset Y := univ.filter (R x)
def rightNeighbors (Z : Finset X) (y : Y) : Finset X := Z.filter (fun x=>R x y)
def neighborUnion (Z : Finset X) : Finset Y := Z.biUnion (leftNeighbors R)

omit [Fintype X] [DecidableEq X] in
private theorem mem_neighborUnion {Z : Finset X} {y : Y} :
    y ∈ neighborUnion R Z ↔ ∃ x ∈ Z, R x y := by
  simp [neighborUnion,leftNeighbors]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
private theorem balance (Z : Finset X) :
    (∑ y : Y, load R Z y) = ∑ x ∈ Z, (leftNeighbors R x).card := by
  classical
  calc
    _ = ∑ y : Y, ∑ x ∈ Z, (if R x y then (1:ℕ) else 0) := by simp [load]
    _ = ∑ x ∈ Z, ∑ y : Y, (if R x y then (1:ℕ) else 0) := Finset.sum_comm
    _ = _ := by simp [leftNeighbors]

/-- The Hall counting part of the covering-pair argument, independently
of the extremal alternating-link construction. -/
theorem hall_count {d : ℕ} (hd : 0 < d)
    (ld : ∀ x : X, (leftNeighbors R x).card = d)
    (rd : ∀ y : Y, load R univ y ≤ d+1)
    (S : Finset X)
    (separate : ∀ ⦃u v : Y⦄, u≠v → load R S u=0 → load R S v=0 →
       ∀ ⦃x : X⦄, x∉S → R x u → ¬R x v)
    (escape : ∀ ⦃u : Y⦄, load R S u=0 → ∀ ⦃x : X⦄, R x u →
       ∃ v : Y, R x v ∧ 2 ≤ load R S v)
    (Z : Finset X) (hz : Disjoint Z S) :
    Z.card ≤ (neighborUnion R Z).card := by
  classical
  let W := neighborUnion R Z
  let H := W.filter (fun y=>load R Z y=d+1)
  let L := W.filter (fun y=>load R Z y<d)
  let U := H.biUnion (rightNeighbors R Z)
  have sumloads (y : Y) : load R Z y + load R S y ≤ d+1 := by
    let A := rightNeighbors R Z y
    let B := rightNeighbors R S y
    have hab : Disjoint A B := Finset.disjoint_left.mpr
      (fun x ha hb => Finset.disjoint_left.mp hz (mem_filter.mp ha).1 (mem_filter.mp hb).1)
    have hsub : A ∪ B ⊆ rightNeighbors R univ y := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact mem_filter.mpr ⟨mem_univ x,(mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨mem_univ x,(mem_filter.mp h).2⟩
    have h := card_le_card hsub
    rw [card_union_of_disjoint hab] at h
    exact h.trans (rd y)
  have high_zero (y : Y) (hy : y ∈ H) : load R S y=0 := by
    have hh := (mem_filter.mp hy).2
    have hs := sumloads y
    omega
  have dj : (H : Set Y).PairwiseDisjoint (rightNeighbors R Z) := by
    intro u hu v hv hn
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have h₁ := mem_filter.mp hx
    have h₂ := mem_filter.mp hy
    exact separate hn (high_zero u hu) (high_zero v hv)
      (fun hs=> Finset.disjoint_left.mp hz h₁.1 hs) h₁.2 h₂.2
  have hu : U.card = H.card*(d+1) := by
    unfold U
    rw [Finset.card_biUnion dj]
    calc
      _ = ∑ _ ∈ H, (d+1) := sum_congr rfl (fun y h=>(mem_filter.mp h).2)
      _ = _ := by simp
  have huL : U ⊆ L.biUnion (rightNeighbors R Z) := by
    intro x hx
    obtain ⟨u,hu,hxu⟩ := mem_biUnion.mp hx
    have hxu := mem_filter.mp hxu
    obtain ⟨v,hxv,hsv⟩ := escape (high_zero u hu) hxu.2
    have hh := sumloads v
    exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨(mem_neighborUnion R).mpr ⟨x,hxu.1,hxv⟩,by omega⟩,
      mem_filter.mpr ⟨hxu.1,hxv⟩⟩
  have cardLR : (L.biUnion (rightNeighbors R Z)).card ≤ L.card*(d-1) := by
    refine Finset.card_biUnion_le.trans ?_
    exact (Finset.sum_le_sum (fun y hy=>show load R Z y ≤ d-1 from by
      have hh := (mem_filter.mp hy).2
      omega)).trans_eq (by simp)
  have hlH : H.card ≤ L.card := by
    have hm := (card_le_card huL).trans cardLR
    rw [hu] at hm
    by_contra h
    have hk : L.card+1 ≤ H.card := by omega
    have hl := Nat.mul_le_mul_right (d+1) hk
    have hdl := Nat.mul_le_mul_left L.card (show d-1 ≤ d+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at hl
    omega
  have zeroOutside (y : Y) (hy : y ∉ W) : load R Z y = 0 := by
    apply card_eq_zero.mpr
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x hx
    exact hy ((mem_neighborUnion R).mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  have hbalance : (∑ y ∈ W, load R Z y)=Z.card*d := by
    rw [Finset.sum_subset (subset_univ _) (fun y _ hy=>zeroOutside y hy),balance R Z]
    simp [ld]
  have hpoint (y : Y) :
      (load R Z y : ℤ) ≤ (d : ℤ) + (if y ∈ H then 1 else 0) - (if y∈L then 1 else 0) := by
    have hh := sumloads y
    by_cases hy : y∈W
    · simp only [H,L,mem_filter,hy,true_and]
      split_ifs <;> omega
    · simp [H,L,hy,zeroOutside y hy]
  have hsum := Finset.sum_le_sum (s:=W) (fun y _=>hpoint y)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hsum
  have hIH : (∑ y ∈ W, (if y∈H then (1:ℤ) else 0)) = H.card := by
    rw [Finset.sum_boole]
    exact congrArg (fun S : Finset Y => (S.card : ℤ))
      (Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (filter_subset _ _)))
  have hIL : (∑ y ∈ W, (if y∈L then (1:ℤ) else 0)) = L.card := by
    rw [Finset.sum_boole]
    exact congrArg (fun S : Finset Y => (S.card : ℤ))
      (Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (filter_subset _ _)))
  rw [hIH,hIL,Finset.sum_const,nsmul_eq_mul] at hsum
  have heq : (∑ y ∈ W, (load R Z y : ℤ)) = ((Z.card*d : ℕ) : ℤ) := by
    exact_mod_cast hbalance
  rw [heq,Nat.cast_mul] at hsum
  have hC : ((Z.card*d : ℕ) : ℤ) ≤ ((W.card*d : ℕ) : ℤ) := by
    push_cast
    omega
  exact Nat.le_of_mul_le_mul_right (by exact_mod_cast hC) hd

end AntimagicResearch.RegularEven
