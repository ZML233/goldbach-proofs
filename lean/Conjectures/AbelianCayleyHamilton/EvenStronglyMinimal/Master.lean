import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Caps

namespace EvenLift
open Equiv Finset
open HamOdd (Cap Uniform Vec entry place)
open scoped Fin.CommRing
variable {A Q E I : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {p : Perm Q} {a : Q} {r : I → Perm A} {i : I}

theorem capPath [Fintype Q] (hp : p.IsCycleOn Set.univ) (hw : Even w) (hl : 3 ≤ w)
    (U : Q → Vec w) (L : List Q) (color : Q → Fin w)
    (order : (a :: L).Pairwise (fun x y => place p a x < place p a y))
    (pairs : Pairs (L.map color))
    (away : ∀ x, x ∉ a :: L → U x = U (p x))
    (opening : Matched (U (p a))) (closing : ∀ j, ¬ evenAt j → U a j = U a (j+1))
    (cross : ∀ x ∈ L, Cap (color x) (U x) (U (p x))) :
    ∃ c, ∀ x, Uniform (U x) c := by
  let S := fun n => U (entry L a n)
  have fst : S 0 = U (p a) := by
    have e := HamOdd.gap hp order U away 0 (by simp)
    simpa [S,HamOdd.entry_tail] using e.symm
  have last : S (L.map color).length = U a := by simp [S,HamOdd.entry_end]
  have step (j) (hj : j < (L.map color).length) :
      Cap (L.map color)[j] (S j) (S (j+1)) := by
    have h : j < L.length := by simpa using hj
    have e := HamOdd.gap hp order U away (j+1) (by simpa)
    simp only [List.getElem_cons_succ,HamOdd.entry_tail] at e
    rw [List.getElem_map]
    unfold S
    rw [HamOdd.entry_lt _ _ h,← e]
    exact cross _ (List.getElem_mem h)
  obtain ⟨z,all⟩ := pairs.propagate hw hl S (fst.symm ▸ opening) step
  rw [last] at z all
  have ac (j) : U a j = U a (j+1) := by
    by_cases he : evenAt j
    · exact z j he
    exact closing j he
  let c := U a 0
  have base : Uniform (U a) c := fun j => sameLevels _ ac j 0
  have u (x) (hx : x ∈ a :: L) : U x = fun _ => c := by
    rcases List.mem_cons.mp hx with rfl|hx
    · exact funext base
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    have e := all c base j (by rw [List.length_map]; omega)
    simpa only [S,HamOdd.entry_lt L a hj] using funext e
  refine ⟨c,fun x => ?_⟩
  have he := HamOdd.all_of_gaps hp U away a (fun _ => c) (funext base) u x
  exact fun j => congrFun he j

namespace Weave
variable {D : Weave v π r E w} {C : Chart v (r i) π p a w} {f : A → ℤ}

def image (C : Chart v (r i) π p a w) (f : A → ℤ) (x : Q) : Vec w :=
  fun j => f (C.pt x j)

namespace Row
variable (h : D.Row i f)
include h

lemma quiet (C : Chart v (r i) π p a w) (x : Q) (hx : x ≠ a)
    (hn : ∀ e, D.hue e = i → D.l e ≠ x) :
    image C f x = image C f (p x) := by
  funext j
  unfold image
  rw [← C.step x j hx]
  apply h.uncut
  intro e t hi he _
  apply hn e hi
  simpa only [C.col,D.leftCol] using congrArg π he

lemma slot (C : Chart v (r i) π p a w) (x : Q) (hx : x ≠ a) (j : Fin w)
    (e : E) (hi : D.hue e = i) (flat : D.left e = C.pt x)
    (simple : D.Simple e) (hm : D.useL e j) :
    Cap j (image C f x) (image C f (p x)) := by
  have rgt (t) : D.right e t = C.pt (p x) t := by rw [← D.across,hi,flat,C.step _ _ hx]
  constructor
  · simpa only [image,flat] using h.first e hi j hm
  · have mr : D.useR e j := (D.types e j).mpr (by rw [ite_eq_right simple.1]; exact hm)
    simpa only [image,rgt] using h.last e hi j mr
  intro t ne ns
  unfold image
  rw [← C.step x t hx]
  apply h.uncut
  intro b s hb he hit
  rw [← flat] at he
  obtain ⟨rfl,rfl⟩ := D.same (hb.trans hi.symm) he
  rcases hit with k|k
  · exact ne (simple.2 _ _ k hm)
  · exact ns (sub_eq_iff_eq_add.mp (simple.2 _ _ k hm))

lemma endcap (C : Chart v (r i) π p a w) (hw : Even w) (shift : evenAt C.delta)
    (e : E) (hi : D.hue e = i) (flat : D.left e = C.pt a)
    (cap : D.cap e) (starts : ∀ j, D.useL e j ↔ ¬evenAt j) :
    Matched (image C f (p a)) ∧ ∀ j, ¬evenAt j → image C f a j = image C f a (j+1) := by
  have rgt (t) : D.right e t = C.pt (p a) (C.delta+t) := by rw [← D.across,hi,flat,C.finish]
  constructor
  · intro t ht
    let j := t - C.delta
    have ej : C.delta+j = t := by simp [j]
    have even : evenAt j := by rw [← ej,plusEq hw] at ht; exact ht.mp shift
    have hu : D.useR e j := by rw [D.types,ite_eq_left cap,starts]; tauto
    have z := h.last e hi j hu
    rw [rgt,rgt,← add_assoc,ej] at z
    exact z
  · intro j hj
    simpa only [image,flat] using h.first e hi j ((starts j).mpr hj)

end Row

structure Capped [Fintype Q] (D : Weave v π r E w) (i : I)
    (C : Chart v (r i) π p a w) where
  L : List Q
  color : Q → Fin w
  order : (a :: L).Pairwise (fun x y => place p a x < place p a y)
  pairs : Pairs (L.map color)
  all : ∀ e, D.hue e = i → D.l e ∈ a :: L
  seam : ∃ e, D.hue e = i ∧ D.left e = C.pt a ∧ D.cap e ∧ ∀ j, D.useL e j ↔ ¬evenAt j
  extra : ∀ x ∈ L, ∃ e, D.hue e = i ∧ D.left e = C.pt x ∧ D.Simple e ∧ D.useL e (color x)

lemma Capped.conn [Finite A] [Fintype Q] (k : D.Capped i C)
    (hp : p.IsCycleOn Set.univ) (hw : Even w) (hl : 3 ≤ w) (shift : evenAt C.delta)
    (f : A → ℤ) (h : D.Row i f) : ∀ x y, f x = f y := by
  obtain ⟨e,hi,flat,cap,starts⟩ := k.seam
  obtain ⟨opening,closing⟩ := h.endcap C hw shift e hi flat cap starts
  have cross (x) (hx : x ∈ k.L) : Cap (k.color x) (image C f x) (image C f (p x)) := by
    obtain ⟨b,hb,hx',sb,hm⟩ := k.extra x hx
    have ne : x ≠ a := fun he => (lt_irrefl _)
      (by simpa only [he] using (List.pairwise_cons.mp k.order).1 x hx)
    exact h.slot C x ne (k.color x) b hb hx' sb hm
  have keep (x) (hx : x ∉ a :: k.L) : image C f x = image C f (p x) := by
    apply h.quiet C x (fun e => hx (List.mem_cons.mpr (.inl e)))
    intro b hb he
    exact hx (he ▸ k.all b hb)
  obtain ⟨c,hc⟩ := capPath hp hw hl _ k.L k.color k.order k.pairs keep opening closing cross
  exact C.constant (f:=f) (c:=c) hc

end Weave
end EvenLift
