import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Schedule

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamOdd.Thin
variable {Q A I : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : I → Perm A} {p : I → Perm Q} {i k : I} {q z : Q}
  {U : Finset Q} {L : List Q} {paint : Q → ℤ}

/- A common cyclic coordinate, constant along every horizontal
   direction, distinguishes pairs of levels one or two apart. -/
structure Heights (v : Perm A) (r : I → Perm A) where
  n : ℕ
  good : 3 ≤ n
  h : A → ZMod n
  vertical : ∀ a, h (v a) = h a + 1
  horiz : ∀ k a, h (r k a) = h a

namespace Heights
variable [Finite A] (H : Heights v r)
  (C : Chart v (r i) π (p i) q w) (D : Chart v (r k) π (p k) z w)

lemma same (x y j) : H.h (C.pt x j) = H.h (C.pt y j) := by
  have b : H.h (C.base x) = H.h (C.base y) := by
    obtain ⟨n,e⟩ := (C.orbit x y).exists_nat_pow_eq
    exact (iter _ (H.horiz i) n (C.base x)).symm.trans (congrArg _ e)
  unfold Chart.pt spin
  rw [increment _ H.vertical,increment _ H.vertical,b]

lemma diff (x y : Q) (a b : ℤ) (e : Net.Script.close a b) :
    H.h (C.pt x (a:Fin w)) ≠ H.h (C.pt y (b:Fin w)) := by
  have one : (1 : ZMod H.n) ≠ 0 := by
    intro h
    have t : H.n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 H.n).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<1) t
    have := H.good
    omega
  have two : (1 : ZMod H.n)+1 ≠ 0 := by
    intro h
    have t : H.n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 H.n).mp (by simpa [one_add_one_eq_two] using h)
    have := Nat.le_of_dvd (by decide : 0<2) t
    have := H.good
    omega
  have next (c : ℤ) :
      H.h (C.pt y ((c+1:ℤ):Fin w)) = H.h (C.pt y (c:Fin w))+1 := by
    rw [Int.cast_add,Int.cast_one,←C.up,H.vertical]
  rw [H.same C x y]
  intro h
  rcases e with e|e|e|e
  · rw [show a=b+1 by omega,next,add_eq_left] at h
    exact one h
  · rw [show b=a+1 by omega,next] at h
    exact one (add_eq_left.mp h.symm)
  · rw [show a=b+1+1 by omega,next,next,add_assoc,add_eq_left] at h
    exact two h
  rw [show b=a+1+1 by omega,next,next,add_assoc] at h
  exact two (add_eq_left.mp h.symm)
end Heights

def Sparse (P : Perm Q) (U : Finset Q) (y : Q) :=
  ∀ e ∈ U, ∀ f ∈ U, Incident P e y → Incident P f y → e=f

namespace Exposed
variable {F : Patch v π r p w i U} {core : Q → Prop} {C : Chart v (r i) π (p i) q w}
  (E : Exposed F core C L (fun y => (paint y:Fin w)))
  (D : Chart v (r k) π (p k) z w) {y : Q}

include E
lemma atCol (hy : ¬core y) (j) (u : F.D.writes (D.pt y j)) :
    ∃ e ∈ L, Incident (p i) e y ∧ D.pt y j = C.pt y (paint e : Fin w) := by
  simpa only [D.col] using E _ u (by rwa [D.col])

lemma unique (incl : ∀ e ∈ L, e ∈ U) (hy : ¬core y) (thin : Sparse (p i) U y)
    (j l) (a : F.D.writes (D.pt y j)) (b : F.D.writes (D.pt y l)) : j=l := by
  obtain ⟨e,he,ie,ej⟩ := E.atCol D hy _ a
  obtain ⟨f,hf,jf,fl⟩ := E.atCol D hy _ b
  obtain rfl := thin e (incl _ he) f (incl _ hf) ie jf
  exact D.inj _ (ej.trans fl.symm)

lemma distinct [Finite A] (H : Heights v r) {x : Q} (hx : ¬ core x) (hy : ¬ core y)
    (sep : ∀ e ∈ L, Incident (p i) e x → ∀ f ∈ L, Incident (p i) f y →
      Net.Script.close (paint e) (paint f))
    (j) (a : F.D.writes (D.pt x j)) (b : F.D.writes (D.pt y j)) : False := by
  obtain ⟨e,he,ie,ej⟩ := E.atCol D hx _ a
  obtain ⟨f,hf,jf,fl⟩ := E.atCol D hy _ b
  apply H.diff C x y _ _ (sep e he ie f hf jf)
  rw [←ej,←fl,H.same D x y]

omit E in
lemma translate [Finite A] (C : Chart v (r i) π (p i) q w) (y : Q) (a : Fin w) :
    ∃ j, D.pt y j=C.pt y a := by
  simpa only [C.col] using D.cover (C.pt y a)

lemma two [Finite A] (hy : ¬core y) :
    ∃ a b, ∀ j, F.D.writes (D.pt y j) → j=a ∨ j=b := by
  obtain ⟨a,ha⟩ := translate D C y (paint y : Fin w)
  obtain ⟨b,hb⟩ := translate D C y (paint ((p i).symm y) : Fin w)
  refine ⟨a,b,?_⟩
  intro j h
  obtain ⟨e,_,ie,t⟩ := E.atCol D hy _ h
  rcases ie with rfl|u
  · exact .inl (D.inj _ (t.trans ha.symm))
  rw [(p i).eq_symm_apply.mpr u] at t
  exact .inr (D.inj _ (t.trans hb.symm))

lemma adjacent [Finite A] (hy : ¬core y) (small : ∀ e, paint e=0 ∨ paint e=1) :
    ∃ a, ∀ j, F.D.writes (D.pt y j) → j=a ∨ j=a+1 := by
  obtain ⟨a,ha⟩ := translate D C y 0
  refine ⟨a,?_⟩
  intro j h
  obtain ⟨e,_,_,t⟩ := E.atCol D hy _ h
  rcases small e with f|f
  · rw [f,Int.cast_zero] at t
    exact .inl (D.inj _ (t.trans ha.symm))
  right
  apply D.inj y
  rw [t,f,Int.cast_one,←D.up,ha,C.up,zero_add]
end Exposed

lemma pickOne {R : Fin w → Prop} (u : ∀ j k, R j → R k → j=k) :
    ∃ a, ∀ j, R j → j=a := by
  by_cases h : ∃ j, R j
  · obtain ⟨j,hj⟩ := h
    exact ⟨j,fun i hi => u i j hi hj⟩
  exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩

lemma pickTwo {R S : Fin w → Prop} (hw : 3 ≤ w)
    (u : ∀ j k, R j → R k → j=k) (v : ∀ j k, S j → S k → j=k)
    (d : ∀ j, R j → S j → False) :
    ∃ a b, a ≠ b ∧ (∀ j, R j → j=a) ∧ (∀ j, S j → j=b) := by
  obtain ⟨a,ha⟩ := pickOne u
  obtain ⟨b,hb⟩ := pickOne v
  by_cases e : a=b
  · subst b
    by_cases h : R a
    · refine ⟨a,a+1,(HamOdd.three_ne hw a).1,ha,?_⟩
      intro j m
      exact (d a h (hb j m ▸ m)).elim
    refine ⟨a+1,a,(HamOdd.three_ne hw a).1.symm,?_,hb⟩
    intro j m
    exact (h (ha j m ▸ m)).elim
  exact ⟨a,b,e,ha,hb⟩

end EvenLift
