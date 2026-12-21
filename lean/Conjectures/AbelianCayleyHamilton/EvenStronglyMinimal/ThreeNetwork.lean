import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Assemblies

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamOdd.Thin HamDecomp
namespace Family
variable {Q A J : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : Option J → Perm A} {p : Option J → Perm Q} {x : Q} {a : J → Q}
  {U : Finset Q} {P : Perm Q}
  [Fintype Q] [Fintype J]

lemma room (k : ℕ) (h : 1 ≤ k) : 8*k < 3^(k+1) := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

lemma preserve {d : Q} {W : Q → Prop} (lab : Labeled P U d W)
    (ne : x ≠ d) (na : ¬ W x) (nb : ¬ W (P x)) : x ∈ U := by
  obtain ⟨f,h,_⟩ := lab
  by_contra m
  obtain ⟨e|e,t⟩ := h x m ne
  · exact na (e ▸ t)
  exact nb (e ▸ t)

lemma star [DecidableEq Q] {q : J → Perm Q}
    (h : Stable P U (links (fun j => q j (a j)) a (fun j => q j (q j (a j))) univ)) :
    Stable P U (arcs q (pools q a false)) := by
  intro f hf hc
  apply h f hf
  rintro _ _ ⟨j,_,rfl,rfl|rfl⟩
  · exact (hc _ _ ⟨j,Sat.member.mpr (.inl rfl),rfl⟩).symm
  exact hc _ _ ⟨j,Sat.member.mpr (.inr (.inl rfl)),rfl⟩

/- All horizontal colours split into odd numbers of circuits.
   Two links per secondary colour suffice, so we can start with
   a path and keep its first two edges untouched. -/
lemma allOdd [Fintype A] [Nonempty A] [Nonempty Q] (S : Data v π r p w)
    (G : SimpleGraph A) (arc : Arcs G (dirs v r))
    (j : J) (hn : 3^(Fintype.card J+1) ≤ Fintype.card Q)
    (odd : ∀ i, Odd (S.bands i).t) :
    PermDecomp G (Fintype.card (Option J) + 1) := by
  classical
  let P := p none
  let q := other p
  have hp := S.tour none
  have sz := HamOdd.Place.size j hn
  obtain ⟨a,x,s⟩ := HamOdd.Place.triples P hp q (fun i => S.tour (some i)) j hn
  let b := fun i => q i (a i)
  let c := fun i => q i (b i)
  have anti (z) : P (P z) ≠ z := (HamOdd.Place.lengths hp sz z).2.1
  have sh : HamOdd.Separate b a c := by
    constructor
    · intro l
      obtain ⟨f,g,h⟩ := s.distinct l
      exact ⟨f.symm,h,g⟩
    intro l k lk y h
    have t := s.apart l k lk y (by change y=a l ∨ y=b l ∨ y=c l; tauto)
    exact ⟨t.2.1,t.1,t.2.2⟩
  obtain ⟨U,miss,count,sparse,lab,_,good⟩ := chooseEdges P hp anti b a c sh (P.symm x) univ
  rw [card_univ] at count
  have clear (y) (hy : Sat.group P x y) : ¬marked a c univ y := by
    rintro ⟨k,_,h|h⟩
    · exact (s.root k y hy).1 h
    exact (s.root k y hy).2.2 h
  have hx : x ∈ U := preserve lab (mt P.eq_symm_apply.mp (HamOdd.Place.lengths hp sz x).1)
    (clear _ (.inl rfl)) (clear _ (.inr (.inl rfl)))
  have hy : P x ∈ U := preserve lab (mt P.eq_symm_apply.mp (anti x))
    (clear _ (.inr (.inl rfl))) (clear _ (.inr (.inr rfl)))
  have kpos : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
  have big := (room _ kpos).trans_le hn
  refine shortRail S G arc sz (a:=a) odd hx hy miss (by omega) ?_ ?_ ?_ count (star good)
  · intro k y h t
    obtain ⟨n,m,l⟩ := s.root k y t
    rcases h with (h|h|h)|⟨h,_⟩
    · exact n h
    · exact m h
    · exact l h
    cases h
  · intro k l kl y h t
    have m : Sat.group (q k) (a k) y := h.resolve_right (by simp)
    obtain ⟨g,u,o⟩ := s.apart k l kl y m
    rcases t with (h|h|h)|⟨h,_⟩
    · exact g h
    · exact u h
    · exact o h
    cases h
  intro k
  have d := sparse k (mem_univ _)
  exact ⟨fun _ he _ hf => inc_unique d.1 he hf,fun _ he _ hf => inc_unique d.2 he hf⟩

end Family

end EvenLift
