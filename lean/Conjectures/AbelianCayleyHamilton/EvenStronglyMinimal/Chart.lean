import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Strands

namespace EvenLift
open Equiv Finset
open HamOdd (place)
open scoped Fin.CommRing

variable {A Q : Type} {v r : Perm A} {p : Perm Q} {π : A → Q} {w : ℕ} [NeZero w]

def evenAt (j : Fin w) := Even j.val

lemma plusEq (hw : Even w) (i j : Fin w) : evenAt (i+j) ↔ (evenAt i ↔ evenAt j) := by
  unfold evenAt
  rw [Fin.val_add,Nat.even_iff,Nat.even_iff,Nat.even_iff,Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp hw)]
  omega

lemma upEq (hw : Even w) (j : Fin w) : evenAt (j+1) ↔ ¬ evenAt j := by
  have hn : 1 < w := by have := NeZero.ne w; rw [Nat.even_iff] at hw; omega
  rw [plusEq hw]
  have h : ¬evenAt (1 : Fin w) := by
    unfold evenAt
    rw [Fin.val_one',Nat.mod_eq_of_lt hn]; decide
  simp [h]

lemma downEq (hw : Even w) (j : Fin w) : evenAt (j-1) ↔ ¬ evenAt j := by
  have h := upEq hw (j-1)
  rw [sub_add_cancel] at h
  tauto

lemma sameLevels {U : Type} (g : Fin w → U) (eq : ∀ j, g j = g (j+1)) (x y) : g x = g y := by
  have all (n : ℕ) : g 0 = g n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← eq,ih]
  simpa using (all x.val).symm.trans (all y.val)

structure Chart (v r : Perm A) (π : A → Q) (p : Perm Q) (a : Q) (w : ℕ) [NeZero w] where
  base : Q → A
  delta : Fin w
  proj : ∀ x, π (base x) = x
  flat : ∀ x, x ≠ a → r (base x) = base (p x)
  turn : r (base a) = spin v w (base (p a)) delta
  comm : ∀ x, r (v x) = v (r x)
  fibres : Fibres v π w
  orbit : ∀ x y, r.SameCycle (base x) (base y)

namespace Chart
variable {a : Q} (C : Chart v r π p a w)

theorem make [Fintype A] [Fintype Q] (F : Fibres v π w) (hp : p.IsCycleOn Set.univ)
    (pr : ∀ x, π (r x) = p (π x)) (hc : ∀ x, r (v x) = v (r x)) (a : Q) :
    Nonempty (Chart v r π p a w) := by
  obtain ⟨x,hx⟩ := F.cover (p a)
  let s (q) := (r ^ place p (p a) q) x
  have proj (q) : π (s q) = q := by unfold s; rw [follows π pr,hx,HamOdd.pow_place hp]
  obtain ⟨b,eb⟩ := F.move (s (p a)) (r (s a)) (by rw [proj,pr,proj])
  refine ⟨⟨s,b,proj,?_,eb.symm,hc,F,?_⟩⟩
  · intro q ne
    unfold s
    rw [HamOdd.strict_next hp _ _ (p.injective.ne ne),pow_succ',Perm.mul_apply]
  · intro u z
    exact (Perm.SameCycle.refl r x).pow_left.pow_right

def pt (x : Q) (j : Fin w) := spin v w (C.base x) j

lemma col (x j) : π (C.pt x j) = x := (C.fibres.proj _ _).trans (C.proj _)
lemma up (x j) : v (C.pt x j) = C.pt x (j+1) := C.fibres.up _ _
lemma zero (x) : C.pt x 0 = C.base x := by simp [pt,spin]

lemma step (x j) (h : x ≠ a) : r (C.pt x j) = C.pt (p x) j := by
  unfold pt spin
  rw [follows (⇑r) C.comm,C.flat x h]

lemma finish (j) : r (C.pt a j) = C.pt (p a) (C.delta+j) := by
  change r ((v^j.val) (C.base a)) = _
  rw [follows (⇑r) C.comm,C.turn]
  exact C.fibres.add _ _ _

lemma inj (x) : Function.Injective (C.pt x) := C.fibres.inj _
lemma cover [Finite A] (u : A) : ∃ j, C.pt (π u) j = u :=
  C.fibres.move _ _ (C.proj _)

lemma parity (B : Bands v r w) (ht : Even B.t) : evenAt C.delta := by
  have he : B.label (C.base (p a)) = B.label (r (C.base a)) := by
    rw [B.right]
    exact (B.same _ _).mpr (C.orbit _ _)
  exact B.even_dist ht _ _ _ he C.turn.symm

lemma label (B : Bands v r w) [NeZero B.t] (x j) :
    B.label (C.pt x j) = B.label (C.base a) + j.val := by
  unfold pt spin
  rw [increment B.label B.rotates,nsmul_one,(B.same _ _).mpr (C.orbit x a)]

lemma constant [Finite A] {f : A → ℤ} {c : ℤ}
    (h : ∀ x j, f (C.pt x j) = c) (x y : A) : f x = f y := by
  obtain ⟨j,hj⟩ := C.cover x
  obtain ⟨t,ht⟩ := C.cover y
  exact (congrArg f hj.symm).trans ((h _ _).trans ((h _ _).symm.trans (congrArg f ht)))

end Chart

variable {I : Type}
structure Data (v : Perm A) (π : A → Q) (r : I → Perm A) (p : I → Perm Q) (w : ℕ)
    [NeZero w] where
  fibres : Fibres v π w
  tour : ∀ i, (p i).IsCycleOn Set.univ
  pr : ∀ i x, π (r i x) = p i (π x)
  comm : ∀ i x, r i (v x) = v (r i x)
  bands : ∀ i, Bands v (r i) w
  width : 4 ≤ w
  even : Even w

namespace Data
variable {p : I → Perm Q} {r : I → Perm A} (S : Data v π r p w)

noncomputable def chart [Fintype A] [Fintype Q] (i) (a) : Chart v (r i) π (p i) a w :=
  Classical.choice (Chart.make S.fibres (S.tour i) (S.pr i) (S.comm i) a)

end Data
end EvenLift
