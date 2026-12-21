import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Colors

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

namespace Net
open HamOdd.Thin Sat
variable {I Q : Type} [Fintype I] {P : Perm Q} {p : I → Perm Q} {a : I → Q}
  {U₀ U : Finset Q} {q r e f : Q} {i j : I}

abbrev markedCol (p : I → Perm Q) (a : I → Q) := Mark p a univ

lemma markA (p : I → Perm Q) (a : I → Q) (i : I) :
    markedCol p a (a i) := ⟨i,mem_univ _,.inl rfl⟩

structure Layout (P : Perm Q) (p : I → Perm Q) (a : I → Q) (U : Finset Q) : Prop where
  frame : Place.Four P p a
  shape : ∀ i, Space (p i) (a i)
  sparse : ∀ y, markedCol p a y → ∀ e ∈ U, ∀ f ∈ U, Incident P e y → Incident P f y → e=f
  label : ∃ j, Labeled P U (a j) (markedCol p a)
  fixed : ∀ x, P x ≠ x ∧ P (P x) ≠ x

namespace Layout
variable (D : Layout P p a U)
include D

lemma far (hI : 3 ≤ Fintype.card I) (i) (z) (hz : markedCol p a z) : Place.Far P (a i) z := by
  obtain ⟨j,_,w⟩ := hz
  by_cases h : i=j
  · subst j
    rcases w with rfl|rfl|rfl
    · have u := (D.fixed (a i)).1
      exact ⟨u.symm,fun e => u (P.eq_symm_apply.mp e)⟩
    · exact (D.frame.good i).1
    exact (D.frame.good i).2
  exact ((D.frame.apart i j h).2 hI).1 _ w

lemma dist (hI : 3 ≤ Fintype.card I) (i j) : P (a i) ≠ P.symm (a j) := by
  intro eq
  have z := P.eq_symm_apply.mp eq
  by_cases h : i=j
  · subst j
    exact (D.fixed _).2 z
  exact ((D.frame.apart i j h).2 hI).2.2.1 z.symm

lemma noAC (hI : 3 ≤ Fintype.card I) (i j) (hi : Incident P e (a i)) :
    ¬Incident P e (p j (p j (a j))) := by
  have neq : a i ≠ p j (p j (a j)) := by
    by_cases eq : i=j
    · subst j
      exact (D.shape i).ac
    exact fun hit => (D.frame.apart i j eq).1 _ (.inl (.inl rfl))
      (.inl (.inr (.inr hit)))
  have h := D.far hI i _ (show markedCol p a (p j (p j (a j))) from ⟨j,mem_univ _,.inr (.inr rfl)⟩)
  unfold Incident at hi ⊢
  simp only [Place.Far,ne_eq,P.eq_symm_apply] at h
  grind only

lemma barrier (hI : 3 ≤ Fintype.card I) {A B : Q}
    (ha : P e=A ∨ markedCol p a (P e) ∧ P (P e)=A)
    (hb : f=B ∨ P B=f ∧ f ≠ P e) (oa : ¬markedCol p a A) (ob : ¬markedCol p a B)
    (ne : A ≠ B) (nd : (∃ i, A=P (a i)) ∨ (∃ j, B=P.symm (a j))) : ¬Gap P U e f := by
  obtain ⟨k,hk⟩ := D.label
  have h1 : ¬markedCol p a (P.symm (a k)) := fun m => (D.far hI k _ m).2 rfl
  have h2 : ¬markedCol p a (P (a k)) := fun m => (D.far hI k _ m).1 rfl
  apply gap_barrier hk (fun z => (D.fixed z).1) (markA p a k) h1 h2 ha hb oa ob ne
  rcases nd with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact .inl (D.dist hI i k)
  · exact .inr (D.dist hI k j).symm

omit D in
lemma pre (hi : Incident P e (a i)) :
    P e=P (a i) ∨ markedCol p a (P e) ∧ P (P e)=P (a i) := by
  rcases hi with rfl|hi
  · exact .inl rfl
  exact .inr ⟨hi.symm ▸ markA p a i,congrArg P hi⟩

omit D in
lemma post (hi : Incident P f (a i)) (he : a i ≠ P e) :
    f=P.symm (a i) ∨ P (P.symm (a i))=f ∧ f ≠ P e := by
  rcases hi with h|h
  · exact .inr ⟨(P.apply_symm_apply _).trans h.symm,h ▸ he⟩
  exact .inl (P.eq_symm_apply.mpr h)

lemma isolated (hI : 3 ≤ Fintype.card I) (he : e ∈ U) (hf : f ∈ U) (ne : e ≠ f)
    (hi : Incident P e (a i)) (hj : Incident P f (a j)) : ¬Gap P U e f := by
  have diff : i ≠ j := by
    rintro rfl
    exact ne (D.sparse _ (markA p a _) e he f hf hi hj)
  have far : a j ≠ P e := by
    rcases hi with rfl|eq
    · exact (D.far hI i _ (markA p a j)).1
    rw [eq]
    exact fun g => (D.frame.apart i j diff).1 _ (.inl (.inl rfl)) (.inl (.inl g.symm))
  exact D.barrier hI (pre hi) (post hj far)
    (fun m => (D.far hI i _ m).1 rfl) (fun m => (D.far hI j _ m).2 rfl)
    (D.dist hI i j) (.inl ⟨_,rfl⟩)

lemma before (hI : 3 ≤ Fintype.card I) (hi : Incident P e (a i))
    (hr : ¬ markedCol p a r) (nr : r ≠ P (a i)) : ¬Gap P U e r :=
  D.barrier hI (pre hi) (.inl rfl) (fun m => (D.far hI i _ m).1 rfl) hr nr.symm (.inl ⟨_,rfl⟩)

lemma after (hI : 3 ≤ Fintype.card I) (hi : Incident P f (a i))
    (hr : ¬ markedCol p a (P e)) (nr : P e ≠ P.symm (a i)) : ¬Gap P U e f :=
  D.barrier hI (.inl rfl) (post hi (fun eq => hr (eq ▸ markA p a i))) hr
    (fun m => (D.far hI i _ m).2 rfl) nr (.inr ⟨_,rfl⟩)

end Layout
end Net

end EvenLift
