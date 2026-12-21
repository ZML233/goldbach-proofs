import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Strip

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

namespace Board
open Classical
variable {A Q E : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {D : Board v π E w} {f : A → ℤ} {T : Strip w} {core : Q → Prop}

lemma simpleVanish [Fintype E] {b : E} (s : D.Simple b) (h : D.weight f b = 0) :
    D.Vanish f b :=
  remove b h (fun _ => False) (fun _ _ m => m.elim) (fun j i a c _ _ => s.2 j i a c)

lemma Cross.equal (h : D.Cross f) (e j) (hu : D.useL e j) :
    jump v f (D.left e j) = jump v f (D.right e j) := by
  rw [jump,jump,h.low _ _ hu,h.high _ _ hu]

lemma jump_eq {x : A} (h : jump v f x = 0) : f (v x) = f x := by
  rw [jump,sub_eq_zero] at h
  exact_mod_cast h

/- The two links in the alternating part share one column. At an
   interior start the other link connects both ends across the strip,
   possibly with one intermediate free vertical edge. -/
structure Domino (D : Board v π E w) (T : Strip w) (edge : Bool → E)
    (core : Q → Prop) : Prop where
  middle : D.right (edge false) = D.left (edge true)
  uses : ∀ b x, D.useL (edge b) x ↔ T.side b x
  west : ∀ j, ¬T.side false j → core (π (D.left (edge false) j)) ∧ D.Loose (D.left (edge false) j)
  east : ∀ j, ¬T.side true j → core (π (D.right (edge true) j)) ∧ D.Loose (D.right (edge true) j)
  centre : ∀ j, T.tail j → core (π (D.left (edge true) j)) ∧ D.Loose (D.left (edge true) j)

namespace Domino
variable {edge : Bool → E} (B : D.Domino T edge core)
   (h : D.Cross f) (hz : ∀ x, core (π x) → D.Loose x → jump v f x = 0)

include B hz in
lemma skip (b : Bool) (x) (u : T.tail x) :
    f (D.left (edge b) (x+1)) = f (D.left (edge b) x) ∧
    f (D.right (edge b) (x+1)) = f (D.right (edge b) x) := by
  have hm := B.centre x u
  have hl := B.west x fun t => T.tip_out u (.inl t)
  have hr := B.east x fun t => T.tip_out u (.inr t)
  rw [← D.leftStep,← D.rightStep]
  cases b
  · rw [B.middle]
    exact ⟨jump_eq (hz _ hl.1 hl.2),jump_eq (hz _ hm.1 hm.2)⟩
  exact ⟨jump_eq (hz _ hm.1 hm.2),jump_eq (hz _ hr.1 hr.2)⟩

include B h hz in
lemma detour (b : Bool) (j : ℕ) (hj : j+1 < T.len) :
    (T.armAt b j →
        f (D.left (edge b) (T.atRank (j+1))) = f (D.right (edge b) (T.atRank (j+1)))) ∧
    (T.armAt b (j+1) →
        f (v (D.left (edge b) (T.atRank j))) = f (v (D.right (edge b) (T.atRank j)))) := by
  constructor
  · intro ar
    have hi := h.high (edge b) (T.atRank j) ((B.uses _ _).mpr ⟨j,by omega,ar,rfl⟩)
    rw [D.leftStep,D.rightStep] at hi
    rcases T.neighbors hj with eq|⟨tail,eq⟩
    · rwa [eq]
    have s := B.skip hz b _ tail
    rw [eq,s.1,s.2,hi]
  · intro ar
    have lo := h.low (edge b) (T.atRank (j+1)) ((B.uses _ _).mpr ⟨_,hj,ar,rfl⟩)
    rw [D.leftStep,D.rightStep]
    rcases T.neighbors hj with eq|⟨tail,eq⟩
    · rwa [eq] at lo
    have s := B.skip hz b _ tail
    rwa [eq,s.1,s.2] at lo

include B h hz in
lemma internal (b : Bool) (j : ℕ) (hj : j+1 < T.len) (hj' : 0 < j) (ar : T.armAt b j) :
    jump v f (D.left (edge b) (T.atRank j)) = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'.ne'
  have step := (B.detour h hz (!b) j (by omega)).1 (T.prev_arm ar)
  have step' := (B.detour h hz (!b) (j+1) hj).2 (T.next_arm ar)
  have eq : jump v f (D.left (edge (!b)) (T.atRank (j+1))) =
            jump v f (D.right (edge (!b)) (T.atRank (j+1))) := by
    rw [jump,jump,step,step']
  have hu : T.side b (T.atRank (j+1)) := ⟨_,by omega,ar,rfl⟩
  cases b
  · have k := B.east _ (T.arms_disjoint hu)
    rw [h.equal _ _ ((B.uses _ _).mpr hu),B.middle]
    exact eq.trans (hz _ k.1 k.2)
  · have k := B.west _ (fun a => T.arms_disjoint a hu)
    rw [← B.middle]
    exact eq.symm.trans (hz _ k.1 k.2)

include B h hz in
lemma clear [Fintype E] (hw : ∀ e, D.weight f e = 0) (b : Bool) : D.Vanish f (edge b) := by
  let good (x) := ∃ j, T.atRank j = x ∧ 0 < j ∧ j+1 < T.len
  apply remove _ (hw _) good
  · rintro _ m ⟨j,rfl,pos,lt⟩
    obtain ⟨i,hi,pi,e⟩ := (B.uses _ _).mp m
    obtain rfl := T.diff hi (by omega : j < T.len) e
    exact B.internal h hz b _ lt pos pi
  intro x y hx hy nx ny
  obtain ⟨i,hi,pi,rfl⟩ := (B.uses _ _).mp hx
  obtain ⟨j,hj,pj,rfl⟩ := (B.uses _ _).mp hy
  rw [T.ends hi hj pi pj (fun t => nx ⟨_,rfl,t⟩) (fun t => ny ⟨_,rfl,t⟩)]

include B in
lemma regular [Fintype E] (only : ∀ e, ¬ D.cap e → D.Simple e ∨ ∃ b, e=edge b) :
    D.Regular core := by
  intro f h hw hz e nc
  rcases only e nc with s|⟨b,rfl⟩
  · exact simpleVanish s (hw _)
  exact B.clear h hz hw b

end Domino

lemma regular_simple [Fintype E] (only : ∀ e, ¬ D.cap e → D.Simple e) :
    D.Regular core := fun _ _ hw _ e nc => simpleVanish (only e nc) (hw e)

end Board

end EvenLift
