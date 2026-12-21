import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.RootPick

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

namespace Net
open HamOdd HamOdd.Thin Colors
variable {Q I : Type} [Fintype I] {P : Perm Q} {U : Finset Q}
  {p : I → Perm Q} {a : I → Q} {L : List Q} {r : Q}
  {wrap : Prop}

structure Script (P : Perm Q) (p : I → Perm Q) (a : I → Q) (U : Finset Q)
    (wrap : Prop) (L : List Q) : Prop where
  frame : Layout P p a U
  distinct : L.Nodup
  mem : ∀ x ∈ L, x ∈ U
  pair : ∀ j (hj : j+1 < L.length), Gap P U L[j] L[j+1]
  length : 2 ≤ L.length
  size : 5 ≤ Colors.slots wrap L.length
  apart : wrap → ∀ i j (hi : i < L.length) (hj : j < L.length),
    (i=0 ∧ j+1=L.length ∨ j=0 ∧ i+1=L.length) → ∀ k,
      Incident P L[i] (a k) → ¬Incident P L[j] (p k (p k (a k)))
  ends : wrap → 3 ≤ Fintype.card I → ∀ k j (hj : j < L.length),
    Incident P L[j] (a k) → 0 < j ∧ j+1 < L.length

variable [Fintype Q]

lemma long_script (hp : P.IsCycleOn Set.univ) (D : Layout P p a U)
    (R : Reserve P p a U r) (o : Ordered P U r L) (big : 6 ≤ L.length) :
    Script P p a U True L := by
  have hr : r ∈ U := (o.mem _).mp (by simp)
  have hpr : P r ∈ U := (o.mem _).mp (by simp)
  have fst (j : ℕ) (hj : j < L.length) (h : j=0) : Gap P U (P r) L[j] := by
    subst j
    exact next_gap hp o.sorted o.mem (i:=1) (by simp; omega)
  have last (j) (hj : j < L.length) (h : j+1=L.length) : Gap P U L[j] r := by
    exact last_gap hp o.sorted o.mem
      (i:=j+2) (by simp; omega) (by simp; omega)
  refine ⟨D,o.nodup,fun _ h => o.incl h,?_,by omega,by simp [Colors.slots];omega,?_,?_⟩
  · intro j hj
    exact next_gap hp o.sorted o.mem (i:=j+2) (by simp; omega)
  · intro _ i j hi hj h k hA hC
    have mi := o.incl (List.getElem_mem hi)
    have mj := o.incl (List.getElem_mem hj)
    apply R.ends k
    rcases h with ⟨u,v⟩|⟨u,v⟩
    · exact .inr ⟨hr,hpr,_,mj,_,mi,hC,hA,last _ hj v,fst _ hi u⟩
    exact .inl ⟨hr,hpr,_,mi,_,mj,hA,hC,last _ hi v,fst _ hj u⟩
  · intro _ large i j hj ht
    have free {z} (h : off P r z) : ¬markedCol p a z :=
      fun ⟨k,_,m⟩ => R.clean k z h (.inl m)
    constructor
    · by_contra! z
      exact D.after large ht (free (.inr (.inr rfl))) (R.buffer large i).2 (fst _ hj (by omega))
    by_contra! z
    exact D.before large ht (free (.inl rfl)) (R.buffer large i).1 (last _ hj (by omega))

structure CapOrder (P : Perm Q) (U : Finset Q) (r : Q) (L : List Q) : Prop where
  sorted : (r :: L).Pairwise (fun x y => place P r x < place P r y)
  mem : ∀ x, x ∈ r :: L ↔ x ∈ U
  len : L.length + 1 = U.card

lemma cap_order (hp : P.IsCycleOn Set.univ) (hr : r ∈ U) : ∃ L, CapOrder P U r L := by
  let _ : LinearOrder Q := LinearOrder.lift' (place P r) (place_injective hp r)
  let T := U.erase r
  let L := T.sort (· ≤ ·)
  have hs : L.Pairwise (fun u v => place P r u < place P r v) :=
    (sortedLT_sort T).pairwise
  have hm (v) : v ∈ L ↔ v ≠ r ∧ v ∈ U := by simp [L,T]
  refine ⟨L,List.pairwise_cons.mpr ⟨?_,hs⟩,?_,?_⟩
  · intro v hv
    have ne := (place_injective hp r).ne ((hm v).mp hv).1
    rw [place_self hp] at ne ⊢
    omega
  · intro v
    rw [List.mem_cons,hm]; grind only
  rw [show L.length=T.card from length_sort _]
  exact card_erase_add_one hr

lemma cap_script (hp : P.IsCycleOn Set.univ) (D : Layout P p a U)
    (o : CapOrder P U r L) (big : 3 ≤ L.length) :
    Script P p a U False L := by
  refine ⟨D,(List.pairwise_cons.mp o.sorted).2.imp
    (fun h e => (Nat.ne_of_lt h) (congrArg (place P r) e)),
    fun t ht => (o.mem t).mp (List.mem_cons.mpr (.inr ht)),?_,by omega,
    by simp [Colors.slots];omega,fun h => h.elim,fun h => h.elim⟩
  intro j hj
  exact next_gap hp o.sorted o.mem (i:=j+1) (by simp; omega)

end Net

end EvenLift
