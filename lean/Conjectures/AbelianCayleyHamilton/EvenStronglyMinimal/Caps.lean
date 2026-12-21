import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Chart

/- The complementary end matchings and paired square changes follow
   Wu and Peng, Hamilton decompositions of abelian Cayley graphs
   in all even valencies, Section 2 (Zenodo 25155562, CC BY 4.0). -/

namespace EvenLift
open Equiv Finset
open HamOdd (Cap Uniform Vec entry place)
open scoped Fin.CommRing

variable {w : ℕ} [NeZero w]
def Matched (U : Vec w) := ∀ j, evenAt j → U j = U (j+1)

namespace Matched
variable {X Y Z : Vec w} {p q : Fin w}

lemma turn (h : Matched X) (hw : Even w) (hl : 3 ≤ w)
    (hp : ¬ evenAt p) (adj : q = p+1 ∨ p = q+1)
    (a : Cap p X Y) (b : Cap q Y Z) : X = Y := by
  have eq : X p = Y p := by
    rcases adj with eq|eq
    · obtain ⟨_,hn,hd⟩ := HamOdd.three_ne hl p
      have e := (upEq hw p).mpr hp
      subst q
      exact a.left.trans ((h _ e).trans ((a.straight _ hd.symm hn.symm).trans
        (b.left.symm.trans a.right.symm)))
    · obtain ⟨hn,_,hd⟩ := HamOdd.three_ne hl q
      subst p
      have e := (not_not.mp (mt (upEq hw q).mpr hp))
      exact (h q e).symm.trans ((a.straight _ hn hd).trans b.left)
  funext i
  by_cases e : i=p
  · rw [e,eq]
  by_cases t : i=p+1
  · rw [t,←a.left,eq,a.right]
  exact a.straight _ e t

lemma pair (h : Matched X) (hw : Even w) (hl : 3 ≤ w)
    (hp : ¬ evenAt p) (adj : q = p+1 ∨ p = q+1)
    (a : Cap p X Y) (b : Cap q Y Z) :
    Matched Z ∧ ∀ c, Uniform Z c → Uniform X c ∧ Uniform Y c := by
  obtain rfl := h.turn hw hl hp adj a b
  have hq : evenAt q := by
    rcases adj with eq|eq
    · rw [eq,upEq hw]; exact hp
    · rw [eq,upEq hw] at hp; tauto
  have not (j i : Fin w) (ej : evenAt j) (ei : evenAt i) : j ≠ i+1 := by
    intro e
    exact ((upEq hw i).mp (e ▸ ej)) ei
  constructor
  · intro j hj
    by_cases e : j=q
    · rw [e]; exact b.right
    rw [← b.straight _ e (not _ _ hj hq),← b.straight _ (not _ _ hq hj).symm
      (fun he => e (add_right_cancel he))]
    exact h j hj
  · intro c hz
    have all : Uniform X c := by
      have base : X q = c := by
        rcases adj with eq|eq
        · subst q
          rw [← a.left,b.straight _ (HamOdd.three_ne hl p).1 (HamOdd.three_ne hl p).2.2]
          exact hz _
        · subst p
          rw [h _ hq,a.left,b.straight _ (HamOdd.three_ne hl q).2.2.symm (HamOdd.three_ne hl q).2.1.symm]
          exact hz _
      intro i
      by_cases e : i=q
      · rwa [e]
      by_cases t : i=q+1
      · rwa [t,← b.left]
      rw [b.straight _ e t]
      exact hz _
    exact ⟨all,all⟩

end Matched

inductive Pairs : List (Fin w) → Prop
  | nil : Pairs []
  | cons {x y : Fin w} {l} : ¬ evenAt x → (y=x+1 ∨ x=y+1) → Pairs l → Pairs (x::y::l)

inductive StringOf : List (Fin w) → Vec w → Vec w → Prop
  | nil {X} : StringOf [] X X
  | cons {x : Fin w} {l X Y Z} : Cap x X Y → StringOf l Y Z → StringOf (x::l) X Z

lemma Pairs.keep {L : List (Fin w)} (hp : Pairs L) (hw : Even w) (hl : 3 ≤ w)
    {X Z : Vec w} (hx : Matched X) (hs : StringOf L X Z) :
    Matched Z ∧ ∀ c, Uniform Z c → Uniform X c := by
  induction hp generalizing X with
  | nil => cases hs; exact ⟨hx,fun _ h => h⟩
  | cons h adj _ ih =>
    cases hs with
    | cons a s =>
      cases s with
      | cons b t =>
        obtain ⟨h1,h2⟩ := hx.pair hw hl h adj a b
        obtain ⟨h3,h4⟩ := ih h1 t
        exact ⟨h3,fun c k => (h2 c (h4 c k)).1⟩

lemma Pairs.propagate {L : List (Fin w)} (hp : Pairs L) (hw : Even w) (hl : 3 ≤ w)
    (s : ℕ → Vec w) (hx : Matched (s 0)) (hs : ∀ j (hj : j < L.length), Cap L[j] (s j) (s (j+1))) :
    Matched (s L.length) ∧
      ∀ c, Uniform (s L.length) c → ∀ j, j ≤ L.length → Uniform (s j) c := by
  induction hp generalizing s with
  | nil =>
    refine ⟨hx,?_⟩
    intro c hc j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact hc
  | @cons x y l h adj ps ih =>
    have a : Cap x (s 0) (s 1) := hs 0 (by simp)
    have b : Cap y (s 1) (s 2) := hs 1 (by simp)
    obtain ⟨hm,restore⟩ := hx.pair hw hl h adj a b
    have step (j : ℕ) (hj : j < l.length) : Cap l[j] (s (j+2)) (s (j+1+2)) := by
      have he := hs (j+2) (by simpa)
      simpa using he
    obtain ⟨hm',res⟩ := ih (fun j => s (j+2)) hm step
    simp only [List.length_cons]
    refine ⟨hm',?_⟩
    intro c hc j hj
    have rc := res c hc
    obtain ⟨z,o⟩ := restore c (rc 0 (Nat.zero_le _))
    rcases (show j=0 ∨ j=1 ∨ 2 ≤ j by omega) with rfl|rfl|two
    · exact z
    · exact o
    simpa only [Nat.sub_add_cancel two] using rc (j-2) (by omega)

end EvenLift
