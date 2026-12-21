import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.CapPlot

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamOdd (Vec Cap Uniform)
variable {Q A I : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : I → Perm A} {p : I → Perm Q} {i : I} {U : Finset Q} {q : Q}
  {X Y Z : Vec w} {a b : Fin w → Prop}

/- The constraints on a function which is constant along every
   surviving edge of one colour, written for two adjacent columns. -/
structure Ribbon (a : Fin w → Prop) (X Y : Vec w) : Prop where
  left : ∀ j, a j → X j = X (j+1)
  right : ∀ j, a j → Y j = Y (j+1)
  straight : ∀ j, ¬a j → ¬a (j-1) → X j = Y j

namespace Ribbon
lemma same (h : Ribbon a X Y) (e : ∀ j, a j ↔ b j) : Ribbon b X Y := by
  rwa [←funext (fun j => propext (e j))]

lemma single {k} (h : Ribbon a X Y) (e : ∀ j, a j ↔ j=k) : Cap k X Y := by
  have t := h.same e
  exact ⟨t.left k rfl,t.right k rfl,fun j n m => t.straight j n (fun u => m (sub_eq_iff_eq_add.mp u))⟩

lemma ofCap {k} (h : Cap k X Y) (e : ∀ j, a j ↔ j=k) : Ribbon a X Y := by
  refine ⟨fun j u => (e j).mp u ▸ h.left,fun j u => (e j).mp u ▸ h.right,?_⟩
  intro j n m
  exact h.straight _ (mt (e j).mpr n) (fun g => m ((e _).mpr (sub_eq_iff_eq_add.mpr g)))

lemma idle (X : Vec w) (e : ∀ j, ¬a j) : Ribbon a X X :=
  ⟨fun j h => (e j h).elim,fun j h => (e j h).elim,fun _ _ _ => rfl⟩

lemma absorb {k} (h : Ribbon a X Y) (cap : Cap k Y Z) (hk : a k)
    (sp : ∀ j, a j → ¬a (j+1)) : Ribbon a X Z := by
  refine ⟨h.left,?_,?_⟩
  · intro j hj
    by_cases e : j=k
    · rw [e]; exact cap.right
    rw [←cap.straight _ e (fun z => sp k hk (z ▸ hj)),
        ←cap.straight (j+1) (fun z => sp j hj (z.symm ▸ hk)) (fun z => e (add_right_cancel z))]
    exact h.right j hj
  intro j n m
  exact (h.straight _ n m).trans (cap.straight _ (fun e => n (e.symm ▸ hk))
    (fun e => m ((sub_eq_iff_eq_add.mpr e).symm ▸ hk)))
end Ribbon

namespace Chart
variable [DecidableEq Q] (C : Chart v (r i) π (p i) q w) (F : Q → Vec w)

def after (y : Q) : Vec w :=
  if y=q then fun j => F (p i q) (C.delta+j) else F (p i y)

lemma straight (y) (h : y≠q) : C.after F y = F (p i y) := if_neg h

lemma cross (f : A → ℤ) (y : Q) (j : Fin w) :
    C.after (Weave.image C f) y j = f (r i (C.pt y j)) := by
  unfold after
  split
  next e => rw [e,C.finish]; rfl
  next h => rw [C.step _ _ h]; rfl

lemma read (M : Plot U w) (plain : ∀ x, ¬ M.cap x)
    (f : A → ℤ) (h : (M.patch C).D.Row i f) (y : Q) :
    Ribbon (fun j => y ∈ U ∧ M.useAt y j) (Weave.image C f y) (C.after (Weave.image C f) y) := by
  refine ⟨?_,?_,?_⟩
  · rintro j ⟨m,hj⟩
    exact h.first ⟨y,m⟩ rfl j hj
  · rintro j ⟨m,hj⟩
    rw [C.cross,C.cross]
    exact h.last ⟨y,m⟩ rfl j ((M.right_use C ⟨y,m⟩ j (plain _)).mpr hj)
  intro j n m
  rw [C.cross]
  apply h.uncut
  intro e k _ eq hit
  rw [M.left] at eq
  have t := congrArg π eq
  rw [C.col,C.col] at t
  subst y
  obtain rfl := C.inj _ eq
  exact hit.elim (fun g => n ⟨e.property,g⟩) (fun g => m ⟨e.property,g⟩)

lemma write [Fintype A] (M : Plot U w) (plain : ∀ x, ¬ M.cap x)
    (h : ∀ y, Ribbon (fun j => y ∈ U ∧ M.useAt y j) (F y) (C.after F y)) :
    ∃ f, Weave.image C f = F ∧ (M.patch C).D.Row i f := by
  choose level spec using C.cover
  let f (u : A) := F (π u) (level u)
  have inv (x j) : f (C.pt x j) = F x j := by
    have e := spec (C.pt x j)
    unfold f
    rw [C.col] at e ⊢
    rw [C.inj _ e]
  have im : Weave.image C f = F := funext fun x => funext (inv x)
  have nxt (x j) : f (r i (C.pt x j)) = C.after F x j := by rw [← C.cross f x j,im]
  refine ⟨f,im,?_,?_,?_⟩
  · intro u hu
    obtain ⟨j,eq⟩ := C.cover u
    generalize π u = x at eq
    subst u
    rw [inv,nxt]
    apply (h x).straight
    · rintro ⟨hx,g⟩
      exact hu ⟨x,hx⟩ j rfl rfl (.inl g)
    rintro ⟨hx,g⟩
    exact hu ⟨x,hx⟩ j rfl rfl (.inr g)
  · intro e _ j hj
    rw [M.left,M.left,inv,inv]
    exact (h e).left j ⟨e.property,hj⟩
  intro e _ j hj
  change f (r i (C.pt e j)) = f (r i (C.pt e (j+1)))
  rw [nxt,nxt]
  exact (h e).right j ⟨e.property,(M.right_use C e j (plain _)).mp hj⟩

end Chart

end EvenLift
