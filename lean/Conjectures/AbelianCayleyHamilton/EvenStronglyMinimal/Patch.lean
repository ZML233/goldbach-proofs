import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Domino

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

/- Each colour can be designed in its own coordinates. Only its
   projection, the occupied positions and the three columns reserved
   for repeated switches are needed when combining colours. -/

variable {A Q I J E : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : I → Perm A} {p : I → Perm Q} {i : I} {U : Finset Q}

namespace Weave
variable (D : Weave v π r E w)
def writes (x : A) := ∃ a, D.used a ∧ D.spot a = x

lemma writes_iff (x) : D.writes x ↔
    (∃ e j, D.useL e j ∧ D.left e j = x) ∨ (∃ e j, D.useR e j ∧ D.right e j = x) := by
  constructor
  · rintro ⟨⟨e,j,_|_⟩,hu,eq⟩
    · exact .inl ⟨_,_,hu,eq⟩
    · exact .inr ⟨_,_,hu,eq⟩
  · rintro (⟨e,j,hu,eq⟩|⟨e,j,hu,eq⟩)
    · exact ⟨(e,j,false),hu,eq⟩
    · exact ⟨(e,j,true),hu,eq⟩

lemma apart_of (mono : ∀ e, D.hue e = i)
    (ne : ∀ a b j k, D.useL a j → D.useR b k → D.left a j ≠ D.right b k) : D.Apart := by
  rintro ⟨a,j,_|_⟩ h ⟨b,k,_|_⟩ g e
  · obtain ⟨rfl,rfl⟩ := D.same ((mono _).trans (mono _).symm) e
    rfl
  · exact (ne _ _ _ _ h g e).elim
  · exact (ne _ _ _ _ g h e.symm).elim
  · obtain ⟨rfl,rfl⟩ := D.sameR ((mono _).trans (mono _).symm) e
    rfl

lemma dry_of (cap : ∀ e u, D.cap e → D.cap u → e=u)
    (ne : ∀ e, D.l e ≠ D.r e) (e) (he : D.cap e) (j) :
    (¬ D.useL e j → D.Dry (D.left e j)) ∧ (D.useL e j → D.Dry (D.right e j)) := by
  have sep (j k) : D.left e j ≠ D.right e k := by
    intro eq
    exact ne e (by simpa only [D.leftCol,D.rightCol] using congrArg π eq)
  constructor
  · rintro nu ⟨b,t,_|_⟩ hu eq c
    · obtain rfl := cap e b he c
      exact nu ((D.index _ eq) ▸ (show D.useL e t from hu))
    · obtain rfl := cap e b he c
      exact sep j t eq.symm
  · rintro u ⟨b,t,_|_⟩ hu eq c
    · obtain rfl := cap e b he c
      exact sep t j eq
    · obtain rfl := cap e b he c
      have jt := (D.sameR (a:=e) (b:=e) (j:=t) (k:=j) rfl eq).2
      have z := (D.types e t).mp hu
      rw [ite_eq_left he,jt] at z
      exact z u
end Weave

structure Patch (v : Perm A) (π : A → Q) (r : I → Perm A) (p : I → Perm Q)
    (w : ℕ) [NeZero w] (i : I) (U : Finset Q) where
  D : Weave v π r U w
  mono : ∀ e, D.hue e = i
  left : ∀ e, D.l e = e.val
  right : ∀ e, D.r e = p i e.val

namespace Patch
variable (F : Patch v π r p w i U)
structure Sound (F : Patch v π r p w i U) (core : Q → Prop) : Prop where
  apart : F.D.Apart
  regular : F.D.Regular core
  heavy : ∀ e, ¬F.D.Simple e → core (F.D.l e) ∧ core (F.D.r e)
  trace : ∀ f, F.D.Row i f → ∀ x y, f x = f y

lemma monoSimple (e) (no : ¬F.D.cap e)
    (one : ∀ j k, F.D.useL e j → F.D.useL e k → j=k) : F.D.Simple e := ⟨no,one⟩

lemma free (a : A) (h : F.D.writes a) :
    ∃ x ∈ U, π a = x ∨ π a = p i x := by
  rcases (F.D.writes_iff _).mp h with ⟨e,j,_,rfl⟩|⟨e,j,_,rfl⟩
  · exact ⟨_,e.property,.inl ((F.D.leftCol e j).trans (F.left e))⟩
  exact ⟨_,e.property,.inr ((F.D.rightCol e j).trans (F.right e))⟩

end Patch

namespace Family
variable {U : I → Finset Q} (F : ∀ i, Patch v π r p w i (U i))

abbrev All (U : I → Finset Q) := Σ i, ↥(U i)

def joint : Weave v π r (All U) w where
  l e := (F e.1).D.l e.2
  r e := (F e.1).D.r e.2
  cap e := (F e.1).D.cap e.2
  left e := (F e.1).D.left e.2
  right e := (F e.1).D.right e.2
  leftCol e := (F e.1).D.leftCol e.2
  rightCol e := (F e.1).D.rightCol e.2
  leftStep e := (F e.1).D.leftStep e.2
  rightStep e := (F e.1).D.rightStep e.2
  useL e := (F e.1).D.useL e.2
  useR e := (F e.1).D.useR e.2
  types e := (F e.1).D.types e.2
  live e := (F e.1).D.live e.2
  hue e := e.1
  across e := by
    have z := (F e.1).D.across e.2
    rwa [(F e.1).mono] at z
  columns := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h eq
    change i=j at h
    subst j
    exact congrArg (Sigma.mk i) ((F i).D.columns a b
      (((F i).mono a).trans ((F i).mono b).symm) eq)
  index e := (F e.1).D.index e.2
  sparse e := (F e.1).D.sparse e.2
  full e := (F e.1).D.full e.2

lemma trace {core : I → Q → Prop} (good : ∀ i, (F i).Sound (core i))
    (i) (f) (h : (joint F).Row i f) : ∀ x y, f x = f y := by
  apply (good i).trace f
  constructor
  · intro x clean
    apply h.uncut
    rintro ⟨j,e⟩ t hj
    change j=i at hj
    subst j
    exact clean e t ((F i).mono e)
  · intro e _ t
    exact h.first ⟨i,e⟩ rfl t
  intro e _ t
  exact h.last ⟨i,e⟩ rfl t

lemma apart {core : I → Q → Prop} (good : ∀ i, (F i).Sound (core i))
    (sep : ∀ i j x, (F i).D.writes x → (F j).D.writes x → i=j) : (joint F).Apart := by
  rintro ⟨⟨i,e⟩,k,b⟩ h ⟨⟨j,d⟩,t,c⟩ u eq
  have he : i=j := sep _ _ ((F j).D.spot (d,t,c)) ⟨(e,k,b),h,eq⟩ ⟨(d,t,c),u,rfl⟩
  subst j
  have same : (e,k,b) = (d,t,c) := (good i).apart
    (show (F i).D.used (e,k,b) from h) (show (F i).D.used (d,t,c) from u) eq
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl⟩ := same
  rfl

lemma regular [Fintype I] {core : I → Q → Prop} (good : ∀ i, (F i).Sound (core i))
    (dis : ∀ i j x, core i x → core j x → i=j) :
    (joint F).Regular (fun _ => True) := by
  intro f h ht hz
  rintro ⟨i,e⟩ nc
  refine (good i).regular f ⟨fun a j => h.low ⟨i,a⟩ j,fun a j => h.high ⟨i,a⟩ j⟩
    (fun a => ht ⟨i,a⟩) ?_ e nc
  intro x hc hx
  apply hz x trivial
  rintro ⟨⟨j,d⟩,t,b⟩ hu eq
  by_cases ne : (F j).D.Simple d
  · exact ne
  have g := (good j).heavy _ ne
  have k : core j (π x) := by
    rw [← eq]
    cases b
    · change core j (π ((F j).D.left d t))
      rw [(F j).D.leftCol]
      exact g.1
    · change core j (π ((F j).D.right d t))
      rw [(F j).D.rightCol]
      exact g.2
  obtain rfl := dis _ _ _ hc k
  exact hx (d,t,b) hu eq

end Family

end EvenLift
