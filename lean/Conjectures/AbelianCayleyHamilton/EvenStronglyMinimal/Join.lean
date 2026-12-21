import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Signed
import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.SatProof

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

namespace Family
open Net
variable {A Q J : Type} [DecidableEq Q] {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : Option J → Perm A} {p : Option J → Perm Q} {U : Finset Q}
  {V : J → Finset Q} {core : Q → Prop} {area : J → Q → Prop} {cap : Q → Prop}

def arcs (p : J → Perm Q) (V : J → Finset Q) (a b : Q) := ∃ j, a ∈ V j ∧ p j a = b

def support (U : Finset Q) (V : J → Finset Q) : Option J → Finset Q
  | none => U
  | some j => V j

def combine (F : Patch v π r p w none U)
    (H : ∀ j, Patch v π r p w (some j) (V j)) :
    ∀ i, Patch v π r p w i (support U V i)
  | none => F
  | some j => H j

abbrev other (p : Option J → Perm Q) (j : J) := p (some j)

omit [DecidableEq Q] in
lemma size [Fintype J] (U : Finset Q) (V : J → Finset Q) (m : ℕ) (len : ∀ i, (V i).card=m) :
    Fintype.card (All (support U V)) = U.card + m * Fintype.card J := by
  rw [Fintype.card_sigma,Fintype.sum_option]
  have hh : (∑ i : J, Fintype.card ↥(support U V (some i))) = ∑ _i : J, m := by
    apply sum_congr rfl
    exact fun i _ => (Fintype.card_coe (V i)).trans (len i)
  rw [hh]
  have z : Fintype.card ↥(support U V none) = U.card := Fintype.card_coe U
  rw [z]
  simp [mul_comm]

omit [DecidableEq Q] in
theorem finish [Fintype A] [Nonempty A] [Fintype Q] [Nonempty Q] [Fintype J]
    (S : Data v π r p w) (G : SimpleGraph A) (a : Arcs G (dirs v r))
    (hn : 9 ≤ Fintype.card Q)
    (F : Patch v π r p w none U) (H : ∀ j, Patch v π r p w (some j) (V j))
    (mf : F.Sound core) (mh : ∀ j, (H j).Sound (area j))
    (protect : ∀ j x, area j x → ¬core x)
    (sep : ∀ i j, i ≠ j → ∀ x, area i x → ¬area j x)
    (belongs : ∀ j x, (H j).D.writes x → area j (π x))
    (free : ∀ j x, F.D.writes x → ¬ (H j).D.writes x)
    (mc : ∀ e, F.D.cap e ↔ cap e.val)
    (one : ∀ x y, cap x → cap y → x=y)
    (plain : ∀ j e, ¬(H j).D.cap e)
    (m : ℕ) (len : ∀ i, (V i).card=m)
    (counts : U.card + m*Fintype.card J + 1 = Fintype.card Q ∨
      U.card + m*Fintype.card J = Fintype.card Q)
    (net : Net.Good (p none) U (arcs (other p) V) cap
      (U.card + m*Fintype.card J = Fintype.card Q)) :
    HamDecomp.PermDecomp G (Fintype.card (Option J) + 1) := by
  classical
  let L := combine F H
  let D := joint L
  let R : Option J → Q → Prop := fun o => o.elim core area
  have gd : ∀ b, (L b).Sound (R b) := by rintro (_|b); exact mf; exact mh b
  have dis : ∀ i j x, R i x → R j x → i=j := by
    rintro (_|i) (_|j) x hx hy
    · rfl
    · exact (protect j x hy hx).elim
    · exact (protect i x hx hy).elim
    by_cases h : i=j
    · exact congrArg some h
    exact (sep i j h x hx hy).elim
  have apartW : D.Apart := by
    apply apart L gd
    rintro (_|i) (_|j) x hx hy
    · rfl
    · exact (free j x hx hy).elim
    · exact (free i x hy hx).elim
    exact dis _ _ (π x) (belongs i x hx) (belongs j x hy)
  have conn : D.Joined := by
    intro f hf
    apply net.conn f
    · intro x hx
      have h := hf ⟨none,⟨x,hx⟩⟩
      change f (F.D.l ⟨x,hx⟩) = f (F.D.r ⟨x,hx⟩) at h
      rwa [F.left,F.right] at h
    rintro x _ ⟨i,hx,rfl⟩
    have h := hf ⟨some i,⟨x,hx⟩⟩
    change f ((H i).D.l ⟨x,hx⟩) = f ((H i).D.r ⟨x,hx⟩) at h
    rwa [(H i).left,(H i).right] at h
  have exactD : D.Exact := by
    rcases counts with tree|unicyc
    · left
      rw [size U V m len,tree]
    right
    refine ⟨(size U V m len).trans unicyc,?_⟩
    intro f hf x
    by_contra ne
    have nz (q) : f q ≠ 0 := fun e => ne (D.toLinks.propagate conn f hf q e x)
    apply net.signed unicyc f nz
    · intro t ht
      let e : ↥U := ⟨t,ht⟩
      have h := hf ⟨none,e⟩
      change f (F.D.l e) + (if F.D.cap e then -f (F.D.r e) else f (F.D.r e)) = 0 at h
      rw [F.left,F.right] at h
      change f e.val = sign cap e.val (f (p none e.val))
      by_cases c : F.D.cap e
      · rw [if_pos c] at h
        rw [sign,if_pos ((mc _).mp c)]; linarith
      rw [if_neg c] at h
      rw [sign,if_neg (mt (mc _).mpr c)]; linarith
    rintro t _ ⟨i,ht,rfl⟩
    let e : ↥(V i) := ⟨t,ht⟩
    have h := hf ⟨some i,e⟩
    change f ((H i).D.l e) + (if (H i).D.cap e then -f ((H i).D.r e)
      else f ((H i).D.r e)) = 0 at h
    rw [if_neg (plain _ _),(H i).left,(H i).right] at h
    exact eq_neg_of_add_eq_zero_left h
  have loc : D.Local := by
    refine ⟨regular L gd dis,D.dry_of ?_ ?_⟩
    · rintro ⟨_|i,e⟩ ⟨_|j,b⟩ h g
      · exact congrArg (Sigma.mk none) (Subtype.ext (one _ _ ((mc _).mp h) ((mc _).mp g)))
      · exact (plain j _ g).elim
      · exact (plain i _ h).elim
      · exact (plain i _ h).elim
    rintro ⟨i,e⟩
    change (L i).D.l e ≠ (L i).D.r e
    rw [(L i).left,(L i).right]
    exact (HamOdd.Place.lengths (S.tour i) hn e.val).1.symm
  exact D.finish a apartW S.fibres.same conn exactD loc S.fibres.cover
    S.fibres.descend (trace L gd)

end Family

end EvenLift
