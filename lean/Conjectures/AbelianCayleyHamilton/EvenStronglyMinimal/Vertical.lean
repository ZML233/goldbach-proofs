import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Balance

namespace EvenLift.Board
open Finset Equiv
noncomputable section
open Classical

variable {A Q E : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {D : Board v π E w} {f : A → ℤ}

def Simple (D : Board v π E w) (e : E) :=
  ¬ D.cap e ∧ ∀ j i, D.useL e j → D.useL e i → j = i

def Loose (D : Board v π E w) (x : A) :=
  ∀ a, D.used a → D.spot a = x → D.Simple a.1

def Dry (D : Board v π E w) (x : A) :=
  ∀ a, D.used a → D.spot a = x → ¬ D.cap a.1

def Vanish (D : Board v π E w) (f : A → ℤ) (e : E) :=
  ∀ j, D.useL e j → jump v f (D.left e j) = 0

structure Cross (D : Board v π E w) (f : A → ℤ) : Prop where
  low : ∀ e j, D.useL e j → f (D.left e j) = f (D.right e j)
  high : ∀ e j, D.useL e j → f (v (D.left e j)) = f (v (D.right e j))

def Regular [Fintype E] (D : Board v π E w) (core : Q → Prop) :=
  ∀ f : A → ℤ, D.Cross f → (∀ e, D.weight f e = 0) →
    (∀ x, core (π x) → D.Loose x → jump v f x = 0) →
    ∀ e, ¬ D.cap e → D.Vanish f e

def Local [Fintype E] (D : Board v π E w) :=
  D.Regular (fun _ => True) ∧
  (∀ e, D.cap e → ∀ j,
    (¬ D.useL e j → D.Dry (D.left e j)) ∧ (D.useL e j → D.Dry (D.right e j)))

lemma remove [Fintype E] (e : E) (ht : D.weight f e = 0)
    (p : Fin w → Prop)
    (zero : ∀ j, D.useL e j → p j → jump v f (D.left e j) = 0)
    (unique : ∀ j i, D.useL e j → D.useL e i → ¬p j → ¬p i → j=i) :
    D.Vanish f e := by
  intro j hj
  by_cases jp : p j
  · exact zero j hj jp
  unfold weight at ht
  rw [sum_eq_single_of_mem j (mem_univ _),ite_eq_left hj] at ht
  · exact ht
  intro i _ ne
  split
  next hi => exact zero i hi (by by_contra h; exact ne (unique i j hi hj h jp))
  rfl

namespace Vertical
variable (h : D.Vertical f)
include h
lemma point (x : A) (hv : ∀ a, D.used a → D.spot a = x → ¬ D.cap a.1 ∧ D.Vanish f a.1) :
    jump v f x = 0 := by
  by_cases hx : D.Free x
  · rw [jump,← h.untouched x hx,sub_self]
  unfold Free at hx
  push Not at hx
  obtain ⟨⟨e,j,_|_⟩,hu,rfl⟩ := hx
  · exact (hv _ hu rfl).2 j hu
  obtain ⟨nc,hz⟩ := hv _ hu rfl
  have use : D.useL e j := by
    change D.useR e j at hu
    change ¬ D.cap e at nc
    simpa only [D.types,nc,ite_false] using hu
  exact (h.equal e j (.inl use)).symm.trans (hz _ use)

lemma vanish [Fintype E] (loc : D.Local) (ht : ∀ e, D.weight f e = 0) :
    ∀ x, jump v f x = 0 := by
  have hs (b) (s : D.Simple b) : D.Vanish f b :=
    remove b (ht b) (fun _ => False) (fun _ _ m => m.elim) (fun j i a c _ _ => s.2 j i a c)
  have no (b) (nc : ¬D.cap b) : D.Vanish f b :=
    loc.1 f ⟨fun e j m => h.low e j (.inl m),fun e j m => h.high e j (.inl m)⟩ ht
      (fun x _ hx => h.point x fun a ha eq => ⟨(hx a ha eq).1,hs _ (hx a ha eq)⟩) b nc
  have ok (x) (hx : D.Dry x) : jump v f x = 0 :=
    h.point x fun a m eq => ⟨hx a m eq,no _ (hx a m eq)⟩
  intro x
  by_cases dry : D.Dry x
  · exact ok x dry
  unfold Dry at dry
  push Not at dry
  obtain ⟨⟨e,j,_|_⟩,hu,rfl,c⟩ := dry
  · exact (h.equal e j (.inr c)).trans (ok _ ((loc.2 e c j).2 hu))
  · change D.useR e j at hu
    change D.cap e at c
    have hl : ¬ D.useL e j := by simpa only [D.types,c,ite_true] using hu
    exact (h.equal e j (.inr c)).symm.trans (ok _ ((loc.2 e c j).1 hl))

lemma finish [Fintype A] [Fintype E] [Fintype Q] [Nonempty Q]
    (ha : D.Apart) (hv : ∀ x, π (v x) = π x)
    (hc : D.Joined) (he : D.Exact) (loc : D.Local)
    (sur : Function.Surjective π)
    (fib : ∀ g : A → ℤ, (∀ x, g x = g (v x)) → ∀ x y, π x = π y → g x = g y) :
    ∀ x y, f x = f y := by
  have all := h.vanish loc (h.balanced ha hv hc he)
  have step (x) : f x = f (v x) := by
    have hx := all x
    rw [jump,sub_eq_zero] at hx
    exact_mod_cast hx.symm
  choose z hz using sur
  have back (x) : f x = f (z (π x)) := fib f step _ _ (hz _).symm
  have glue (e) : f (z (D.l e)) = f (z (D.r e)) := by
    obtain ⟨j,hj⟩ := D.live e
    have ht := h.low _ _ (.inl hj)
    rwa [back (D.left e j),back (D.right e j),D.leftCol,D.rightCol] at ht
  intro x y
  rw [back x,back y]
  exact hc (fun q => f (z q)) glue _ _

end Vertical
end
end EvenLift.Board
