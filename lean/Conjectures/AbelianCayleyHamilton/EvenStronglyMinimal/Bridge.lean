import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Ribbon

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamOdd (Vec Uniform)
variable {Q A I : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : I → Perm A} {p : I → Perm Q} {i : I} {x : Q}

namespace Bridge
open Sat
variable [DecidableEq Q]
  (C : Chart v (r i) π (p i) ((p i).symm x) w)

def returned (C : Chart v (r i) π (p i) ((p i).symm x) w) (X : Vec w) : Vec w :=
  fun j => X (C.delta+j)

def endAt (F : Q → Vec w) (z : Q) : Vec w :=
  if z=x then returned C (F x) else F z

lemma next (F : Q → Vec w) (y : Q) : C.after F y = endAt C F (p i y) := by
  unfold Chart.after endAt
  by_cases e : y=(p i).symm x
  · rw [if_pos e,e,(p i).apply_symm_apply,if_pos rfl]; rfl
  rw [if_neg e,if_neg (mt (p i).eq_symm_apply.mpr e)]

lemma normal (F : Q → Vec w) (y : Q) (ne : p i y ≠ x) :
    C.after F y = F (p i y) := by rw [next,endAt,if_neg ne]

/- Extend three vectors to a whole tour, keeping all the other
   transitions straight. The run lemma then applies without change. -/
lemma three [Fintype A] (hx : Space (p i) x)
    (T : Strip w) (B : Bands v (r i) w) (cnt : T.n+1=B.t ∨ T.n=B.t ∧ Odd B.t)
    (X Y Z : Vec w) (l : Ribbon (T.side false) X Y)
    (m : Ribbon (T.side true) Y Z) (u : Ribbon T.tail Z (returned C X)) :
    ∃ c, Uniform X c ∧ Uniform Y c ∧ Uniform Z c ∧ Uniform (returned C X) c := by
  let P := p i
  let F (y) := if y=x then X else if y=P x then Y else
      if y=P (P x) then Z else returned C X
  have a : F x = X := if_pos rfl
  have b : F (P x) = Y := by simp [F,P,hx.ab.symm]
  have d : F (P (P x)) = Z := by simp [F,P,hx.ac.symm,hx.bc.symm]
  have rest (y) (ne : ¬group P x y) : F y = returned C X := by
    simp [F,ne,show y ≠ x from fun e => ne (.inl e),
      show y ≠ P x from fun e => ne (.inr (.inl e)),
      show y ≠ P (P x) from fun e => ne (.inr (.inr e))]
  have last (y) (h : y≠x) (k : y≠P x) : C.after F y = returned C X := by
    rw [next,endAt]
    split
    · rw [a]
    next n =>
      apply rest
      rintro (e|e|e)
      · exact n e
      · exact h (P.injective e)
      exact k (P.injective e)
  let M := plot hx T
  have all (y) :
      Ribbon (fun j => y ∈ field P x T.more ∧ M.useAt y j) (F y) (C.after F y) := by
    by_cases he : y=x
    · subst y
      rw [normal C _ _ hx.ab.symm,a,b]
      refine l.same ?_
      intro j
      change _ ↔ x ∈ field P x T.more ∧ use P x T x j
      simp [member,atA]
    by_cases hf : y=P x
    · subst y
      rw [normal C _ _ hx.ac.symm,b,d]
      refine m.same ?_
      intro j
      change _ ↔ P x ∈ field P x T.more ∧ use P x T (P x) j
      rw [atB hx]
      simp [member]
    rw [last _ he hf]
    by_cases hg : y=P (P x)
    · subst y
      rw [d]
      refine u.same ?_
      intro j
      change _ ↔ P (P x) ∈ field P x T.more ∧ use P x T (P (P x)) j
      rw [atC hx]
      exact ⟨fun h => ⟨member.mpr (.inr (.inr ⟨rfl,h.1⟩)),h⟩,And.right⟩
    rw [rest _ (show ¬group P x y by unfold group; tauto)]
    apply Ribbon.idle
    rintro j ⟨hy,_⟩
    rcases member.mp hy with h|h|⟨h,_⟩
    · exact he h
    · exact hf h
    exact hg h
  obtain ⟨f,im,row⟩ := C.write F M (fun _ => id) all
  obtain ⟨R⟩ := Sat.run hx T C B cnt
  let c := f (C.pt x 0)
  have same (y) : Uniform (F y) c := by rw [←im]; exact fun j => R.conn f row _ _
  have hx' : Uniform X c := a ▸ same x
  exact ⟨c,hx',b ▸ same (P x),d ▸ same (P (P x)),fun j => hx' _⟩
end Bridge

end EvenLift
