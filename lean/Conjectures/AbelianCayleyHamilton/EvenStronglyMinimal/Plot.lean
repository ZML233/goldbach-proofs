import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Patch

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

variable {A Q I : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : I → Perm A} {p : I → Perm Q} {i : I} {U : Finset Q} {a : Q}

structure Plot (U : Finset Q) (w : ℕ) [NeZero w] where
  cap : Q → Prop
  useAt : Q → Fin w → Prop
  live : ∀ x ∈ U, ∃ j, useAt x j
  sep : ∀ x ∈ U, ∀ j, useAt x j → ¬ useAt x (j+1)
  full : ∀ x ∈ U, cap x → ∀ j, useAt x j ↔ ¬ useAt x (j+1)

namespace Plot
variable (M : Plot U w) (C : Chart v (r i) π (p i) a w)

open Classical in
def patch : Patch v π r p w i U where
  D := {
    l := (↑)
    r e := p i e
    cap e := M.cap e
    left e := C.pt e
    right e j := r i (C.pt e j)
    leftCol e := C.col e
    rightCol e j := by
      by_cases he : e.val = a
      · rw [he,C.finish,C.col]
      rw [C.step _ _ he,C.col]
    leftStep e := C.up e
    rightStep e j := by rw [← C.comm,C.up]
    useL e := M.useAt e
    useR e j := if M.cap e then ¬ M.useAt e j else M.useAt e j
    types _ _ := Iff.rfl
    live e := M.live _ e.property
    hue _ := i
    across _ _ := rfl
    columns _ _ _ := Subtype.ext
    index e := C.inj e
    sparse e := M.sep _ e.property
    full e := M.full _ e.property }
  mono _ := rfl
  left _ := rfl
  right _ := rfl

lemma left (e j) : (M.patch C).D.left e j = C.pt e.val j := rfl

lemma right (e j) (ne : e.val ≠ a) : (M.patch C).D.right e j = C.pt (p i e.val) j :=
  C.step _ _ ne

lemma wrap (e j) (eq : e.val = a) : (M.patch C).D.right e j = C.pt (p i a) (C.delta+j) := by
  change r i (C.pt e.val j) = _
  rw [eq,C.finish]

lemma right_use (e j) (nc : ¬ M.cap e.val) :
    (M.patch C).D.useR e j ↔ M.useAt e.val j := by
  classical
  rw [(M.patch C).D.types,ite_eq_right (show ¬(M.patch C).D.cap e from nc)]
  rfl

lemma apart
    (flat : ∀ x ∈ U, x ≠ a → ¬M.cap x ∧
      ∀ j, M.useAt x j → p i x ∈ U → ¬M.useAt (p i x) j)
    (seam : ∀ e : ↥U, e.val = a → ∀ j, (M.patch C).D.useR e j →
      p i a ∈ U → ¬ M.useAt (p i a) (C.delta+j)) : (M.patch C).D.Apart := by
  apply (M.patch C).D.apart_of (M.patch C).mono
  intro b e k j hb he h
  have eq : b.val = p i e.val := by
    have f := congrArg π h
    rw [(M.patch C).D.leftCol,(M.patch C).D.rightCol] at f
    exact f
  rw [M.left,eq] at h
  change M.useAt b.val k at hb
  by_cases t : e.val=a
  · rw [M.wrap C _ _ t,t] at h
    rw [t] at eq
    rw [eq,C.inj _ h] at hb
    exact seam _ t j he (eq ▸ b.property) hb
  rw [M.right C _ _ t] at h
  rw [eq,C.inj _ h] at hb
  have g := flat _ e.property t
  exact g.2 j ((M.right_use C _ _ g.1).mp he) (eq ▸ b.property) hb

lemma flat_write (h : ∀ x ∈ U, x ≠ a ∧ ¬M.cap x)
    {u} (hu : (M.patch C).D.writes u) :
    ∃ x ∈ U, ∃ j, M.useAt x j ∧ (u=C.pt x j ∨ u=C.pt (p i x) j) := by
  rcases ((M.patch C).D.writes_iff _).mp hu with ⟨e,j,m,rfl⟩|⟨e,j,m,rfl⟩
  · exact ⟨_,e.property,_,m,.inl rfl⟩
  have t := h _ e.property
  exact ⟨_,e.property,j,(M.right_use C _ _ t.2).mp m,.inr (M.right C e j t.1)⟩

end Plot

namespace Patch
variable (F : Patch v π r p w i U) {x : Q}
  (C : Chart v (r i) π (p i) a w) {T : Strip w} {e g : ↥U}

/- The two nonsingleton links can be identified without referring to
   the particular labels of other, single links of the colour. -/
structure Block (F : Patch v π r p w i U) (C : Chart v (r i) π (p i) a w)
    (T : Strip w) (x : Q) (e g : ↥U) : Prop where
  sep : x ≠ p i x ∧ x ≠ p i (p i x) ∧ p i x ≠ p i (p i x)
  first : F.D.left e = C.pt x
  second : F.D.left g = C.pt (p i x)
  step : F.D.right e = C.pt (p i x)
  next : F.D.right g = C.pt (p i (p i x))
  plain : ¬ F.D.cap e ∧ ¬ F.D.cap g
  west : ∀ j, F.D.useL e j ↔ T.side false j
  east : ∀ j, F.D.useL g j ↔ T.side true j
  rest : ∀ b, b ≠ e → b ≠ g → F.D.Simple b

namespace Block
variable {C F} (B : F.Block C T x e g)
include B

lemma loose (q) (j : Fin w)
    (west : q=x ∨ q=p i x → ¬T.side false j)
    (east : q=p i x ∨ q=p i (p i x) → ¬T.side true j) :
    F.D.Loose (C.pt q j) := by
  have ident {v t} (h : C.pt v t = C.pt q j) : v=q ∧ t=j := by
    have hq := congrArg π h
    rw [C.col,C.col] at hq
    subst v
    exact ⟨rfl,C.inj _ h⟩
  have ordinary (b t) (nc : ¬F.D.cap b) (u : F.D.useR b t) : F.D.useL b t := by
    have := (F.D.types _ _).mp u
    rwa [ite_eq_right nc] at this
  rintro ⟨b,t,side⟩ hu eq
  change F.D.Simple b
  apply B.rest
  · rintro rfl
    cases side
    · have h : C.pt x t = C.pt q j := by rw [←B.first]; exact eq
      obtain ⟨rfl,rfl⟩ := ident h
      exact west (.inl rfl) ((B.west _).mp hu)
    · have h : C.pt (p i x) t = C.pt q j := by rw [←B.step]; exact eq
      obtain ⟨rfl,rfl⟩ := ident h
      exact west (.inr rfl) ((B.west _).mp (ordinary _ _ B.plain.1 hu))
  · rintro rfl
    cases side
    · have h : C.pt (p i x) t = C.pt q j := by rw [←B.second]; exact eq
      obtain ⟨rfl,rfl⟩ := ident h
      exact east (.inl rfl) ((B.east _).mp hu)
    · have h : C.pt (p i (p i x)) t = C.pt q j := by rw [←B.next]; exact eq
      obtain ⟨rfl,rfl⟩ := ident h
      exact east (.inr rfl) ((B.east _).mp (ordinary _ _ B.plain.2 hu))

lemma vertical (core : Q → Prop) (hx : core x) (hy : core (p i x)) (hz : core (p i (p i x))) :
    F.D.Regular core ∧ (∀ b, ¬F.D.Simple b → core (F.D.l b) ∧ core (F.D.r b)) := by
  let edge : Bool → ↥U := fun c => if c then g else e
  obtain ⟨xy,xz,yz⟩ := B.sep
  have dom : F.D.Domino T edge core := by
    constructor
    · exact B.step.trans B.second.symm
    · intro b
      cases b
      · exact B.west
      exact B.east
    · intro j nj
      change core (π (F.D.left e j)) ∧ F.D.Loose (F.D.left e j)
      rw [B.first,C.col]
      exact ⟨hx,B.loose _ _ (fun _ => nj) (by tauto)⟩
    · intro j nj
      change core (π (F.D.right g j)) ∧ F.D.Loose (F.D.right g j)
      rw [B.next,C.col]
      exact ⟨hz,B.loose _ _ (by grind only) (fun _ => nj)⟩
    · intro j t
      change core (π (F.D.left g j)) ∧ F.D.Loose (F.D.left g j)
      rw [B.second,C.col]
      exact ⟨hy,B.loose _ _ (fun _ m => T.tip_out t (.inl m)) (fun _ m => T.tip_out t (.inr m))⟩
  have classify (b) (h : ¬ F.D.Simple b) : b=e ∨ b=g := by
    by_contra! a
    exact h (B.rest b a.1 a.2)
  constructor
  · apply dom.regular
    intro b _
    by_cases h : F.D.Simple b
    · exact Or.inl h
    exact Or.inr ((classify _ h).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩))
  intro b nb
  rw [← F.D.leftCol b 0,← F.D.rightCol b 0]
  rcases classify b nb with rfl|rfl
  · rw [B.first,B.step,C.col,C.col]
    exact ⟨hx,hy⟩
  rw [B.second,B.next,C.col,C.col]
  exact ⟨hy,hz⟩

end Block
end Patch

end EvenLift
