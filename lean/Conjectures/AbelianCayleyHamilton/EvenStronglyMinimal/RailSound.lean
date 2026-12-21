import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Rail

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamOdd (Uniform Vec Cap gap entry entry_lt entry_end entry_tail all_of_gaps)
open HamOdd.Thin
variable {Q A I : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : I → Perm A} {p : I → Perm Q} {i : I} {x : Q}
  {U : Finset Q} {T : Strip w} {L : List Q} {paint : Q → ℤ}

namespace Rail
open Bridge
variable [DecidableEq Q] [Fintype Q] [Fintype A]
  (C : Chart v (r i) π (p i) ((p i).symm x) w)

lemma trace (hp : (p i).IsCycleOn Set.univ) (hx : Sat.Space (p i) x)
    (o : Ordered (p i) U x L) (B : Bands v (r i) w) (H : Track L T paint)
    (cnt : T.n+1=B.t ∨ T.n=B.t ∧ Odd B.t)
    (f : A → ℤ) (hf : ((plot (p i) x U T paint).patch C).D.Row i f) :
    ∀ a b, f a = f b := by
  let P := p i
  let F := Weave.image C f
  let G := endAt C F
  have eq (y) (ne : y≠x) : G y = F y := ite_eq_right ne
  have back : G x = returned C (F x) := ite_eq_left rfl
  have read (y) : Ribbon (fun j => y ∈ U ∧ use P x T paint y j) (F y) (G (P y)) := by
    have t := C.read (plot (p i) x U T paint) (fun _ => id) f hf y
    rw [Bridge.next] at t
    exact t
  have quiet (y) (hy : y ∉ x :: P x :: L) : G y = G (P y) := by
    have ny := mt (o.mem y).mpr hy
    rw [eq _ (fun z => hy (List.mem_cons.mpr (.inl z)))]
    exact funext fun j => (read y).straight j (fun m => ny m.1) (fun m => ny m.1)
  have active (y) (hy : y ∈ U) : Ribbon (use P x T paint y) (F y) (G (P y)) :=
    (read y).same (fun _ => and_iff_right hy)
  have l : Ribbon (T.side false) (F x) (F (P x)) := by
    rw [←eq _ hx.ab.symm]
    exact (active x ((o.mem _).mp (by simp))).same left
  let V := fun j => G (entry L x j)
  have start : G (P (P x)) = V 0 := by
    have t := gap hp o.sorted G quiet 1 (by simp)
    simpa only [List.getElem_cons_succ,List.getElem_cons_zero,entry_tail] using t
  have stop : V L.length = returned C (F x) := by simp [V,entry_end,back]
  have m : Ribbon (T.side true) (F (P x)) (V 0) := by
    rw [←start]
    exact (active (P x) ((o.mem _).mp (by simp [P]))).same (right hx)
  have edge (j) (hj : j<L.length) : Cap (paint L[j] : Fin w) (V j) (V (j+1)) := by
    have e : G (P L[j]) = V (j+1) := by
      have t := gap hp o.sorted G quiet (j+2) (by simp; omega)
      simpa only [List.getElem_cons_succ,entry_tail] using t
    have hy := List.getElem_mem hj
    have z := outside o hy
    have b : V j = F L[j] := by rw [show V j=G (entry L x j) from rfl,entry_lt _ _ hj,eq _ z.1]
    rw [b,←e]
    exact (active _ (o.incl hy)).single (extra z.1 z.2)
  obtain ⟨Z,my,last,restore⟩ := H.collapse (T.long.trans_lt T.bound) (F (P x)) V m edge
  rw [stop] at last
  obtain ⟨c,base,nxt,fin,endcol⟩ := three C hx T B cnt (F x) (F (P x)) Z l my last
  have chain := restore c fin (stop.symm ▸ endcol)
  have u : G x = fun _ => c := by rw [back]; exact funext endcol
  have all (y) (h : y ∈ x :: P x :: L) : G y = fun _ => c := by
    rcases List.mem_cons.mp h with rfl|h
    · exact u
    rcases List.mem_cons.mp h with rfl|h
    · rw [eq _ hx.ab.symm]; exact funext nxt
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem h
    simpa only [V,entry_lt _ _ hj] using funext (chain j hj.le)
  apply C.constant (c:=c)
  intro y
  by_cases e : y=x
  · subst y; exact base
  change Uniform (F y) c
  rw [←eq y e,all_of_gaps hp G quiet x _ u all y]
  exact fun _ => rfl

lemma sound (hp : (p i).IsCycleOn Set.univ) (hx : Sat.Space (p i) x)
    (o : Ordered (p i) U x L) (B : Bands v (r i) w) (H : Track L T paint)
    (cnt : T.n+1=B.t ∨ T.n=B.t ∧ Odd B.t)
    (safe : (p i).symm x ∈ U → T.more=true) :
    ((plot (p i) x U T paint).patch C).Sound (Sat.group (p i) x) := by
  obtain ⟨e,g,h⟩ := block (T:=T) (paint:=paint) C hx o
  have V := h.vertical (Sat.group (p i) x) (.inl rfl) (.inr (.inl rfl)) (.inr (.inr rfl))
  exact ⟨apart C hp hx o B H cnt safe,V.1,V.2,trace C hp hx o B H cnt⟩

end Rail

end EvenLift
