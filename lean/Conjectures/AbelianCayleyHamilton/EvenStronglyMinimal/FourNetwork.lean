import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.ThreeNetwork

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

open HamOdd.Thin HamDecomp Sat Net
namespace Family
variable {Q A J : Type} {w : ℕ} [NeZero w] {v : Perm A} {π : A → Q}
  {r : Option J → Perm A} {p : Option J → Perm Q} {x : Q} {a : J → Q}
  {U U₀ : Finset Q} {P : Perm Q} {q : J → Perm Q}
  [Fintype Q] [Fintype J]

def Clear (P : Perm Q) (q : J → Perm Q) (a : J → Q) (x : Q) :=
  ∀ j y, area (q j) (a j) true y → ¬ Crown.core P x y

lemma freeCap (P : Perm Q) (q : J → Perm Q) (a : J → Q) (j : J)
    (hn : 3^(Fintype.card J+1) ≤ Fintype.card Q) : ∃ x, Clear P q a x := by
  classical
  have kpos : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
  let bad (i) := Place.four (q i) (a i) ∪ Place.pos P (Place.four (q i) (a i))
  have bnd (i) : (bad i).card ≤ 8 := by
    have t : (Place.four (q i) (a i)).card ≤ 4 := List.toFinset_card_le _
    exact (card_union_le _ _).trans (Nat.add_le_add t ((Place.pos_size P _).trans t))
  have cost := HamOdd.Place.cost_union univ bad _ bnd
  rw [card_univ] at cost
  obtain ⟨x,hx⟩ := HamOdd.Place.fresh (cost.trans_lt ((room _ kpos).trans_le hn))
  refine ⟨x,?_⟩
  intro i y hy e
  have h := Place.mem_four.mpr hy
  apply hx
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_union.mpr ?_⟩
  rcases e with rfl|rfl
  · exact .inl h
  exact .inr (mem_image.mpr ⟨_,h,P.symm_apply_apply _⟩)

lemma frameOf (hp : P.IsCycleOn Set.univ) (hn : 9 ≤ Fintype.card Q)
    (f : Place.Four P q a) (s : ∀ i, Space (q i) (a i)) (j : J)
    (t : Net.Thin P U₀ U (Mark q a univ)) (init : ∀ e, e ∉ U₀ → e=a j) :
    Layout P q a U := by
  refine ⟨f,s,fun _ hy _ he _ hg => t.unique hy he hg,⟨j,t.labels (a j) init⟩,?_⟩
  intro y
  have h := HamOdd.Place.lengths hp hn y
  exact ⟨h.1,h.2.1⟩

lemma keep (t : Net.Thin P U₀ U (Mark q a univ)) (hx : x ∈ U₀)
    (clear : Clear P q a x) : x ∈ U := by
  apply t.preserve x hx
  · rintro ⟨j,_,m⟩
    exact clear j x (.inl m) (.inl rfl)
  rintro ⟨j,_,m⟩
  exact clear j (P x) (.inl m) (.inr rfl)

lemma initial [DecidableEq Q] (hp : P.IsCycleOn Set.univ) (x d : Q) (dx : d ≠ x)
    (m : ℕ) (hm : m < Fintype.card Q) (cap : Even (Fintype.card Q) ∨ Even (Fintype.card Q-m)) :
    ∃ V : Finset Q, x ∈ V ∧ (∀ e, e ∉ V → e=d) ∧
      (V.card+1=Fintype.card Q ∨ V.card=Fintype.card Q) ∧ Odd (V.card-m) ∧
      Net.Good P V (fun _ _ => False) (fun y => y=x) (V.card=Fintype.card Q) := by
  by_cases he : Even (Fintype.card Q-m)
  · have u := card_erase_add_one (mem_univ d)
    rw [card_univ] at u
    refine ⟨univ.erase d,mem_erase.mpr ⟨dx.symm,mem_univ _⟩,
      fun e h => by simpa using h,.inl u,?_,start P hp d _,fun h => False.elim (by omega)⟩
    rw [Nat.odd_iff]; rw [Nat.even_iff] at he
    omega
  have g := cap.resolve_right he
  have h : Net.Good P univ (fun _ _ => False) (fun y => y=x) True :=
    Net.full hp x (fun y => by simp [g])
  exact ⟨univ,mem_univ _,fun e a => (a (mem_univ _)).elim,.inr card_univ,
    by rw [card_univ]; exact Nat.not_even_iff_odd.mp he,h.conn,fun _ => h.signed trivial⟩

variable [Fintype A] [Nonempty A] [Nonempty Q]
  (S : Data v π r p w) (G : SimpleGraph A) (arc : Arcs G (dirs v r))
  (H : Heights v r) (j : J) (hn : 3^(Fintype.card J+1) ≤ Fintype.card Q)
  (even : Even (S.bands none).t)
include S arc H j hn even

lemma withCap (f : Place.Four (p none) (other p) a)
    (cap : Even (Fintype.card Q) ∨ Even (Fintype.card Q-3*Fintype.card J)) :
    PermDecomp G (Fintype.card (Option J) + 1) := by
  classical
  have sz := HamOdd.Place.size j hn
  have kpos : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
  have large := (room _ kpos).trans_le hn
  have shape (i) := space (S.tour (some i)) sz (a i)
  obtain ⟨x,clear⟩ := freeCap (p none) (other p) a j hn
  have ne : a j ≠ x := fun e => clear j (a j) (.inl (.inl rfl)) (.inl e)
  obtain ⟨V,hx,unique,count,odd,beginning⟩ := initial (S.tour none) x (a j) ne (3*Fintype.card J)
    (by omega) cap
  obtain ⟨U,size,thin,net⟩ := Net.done f shape beginning
  have lay := frameOf (S.tour none) sz f shape j thin unique
  have hx' := keep thin hx clear
  rw [←size,Nat.add_sub_cancel] at odd
  exact crown S G arc sz H even lay hx' clear (by omega) odd (by omega)
    ⟨net.conn,fun e => net.signed (size.symm.trans e)⟩

lemma withoutCap (f : Place.Four (p none) (other p) a)
    (no : ¬(Even (Fintype.card Q) ∨ Even (Fintype.card Q-3*Fintype.card J))) :
    PermDecomp G (Fintype.card (Option J) + 1) := by
  classical
  have sz := HamOdd.Place.size j hn
  have kpos : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨j⟩
  have large := (room _ kpos).trans_le hn
  have shape (i) := space (S.tour (some i)) sz (a i)
  obtain ⟨n,e⟩ := not_or.mp no
  have beginning : Net.Good (p none) univ (fun _ _ => False) (fun _ => False) True :=
    Net.full (S.tour none) (a j) (fun _ => by simp [n])
  obtain ⟨U,size,thin,net⟩ := Net.done f shape beginning
  rw [card_univ] at size
  have lay := frameOf (S.tour none) sz f shape j thin (fun y h => (h (mem_univ y)).elim)
  rw [Nat.even_iff] at n e
  have many : 2 ≤ Fintype.card J := by omega
  obtain ⟨x,res⟩ := reserve (S.tour none) many sz hn (by omega) lay
  have kept (y) (hy : off (p none) x y) (hz : off (p none) x (p none y)) : y ∈ U := by
    apply thin.preserve _ (mem_univ _)
    · rintro ⟨i,_,m⟩
      exact res.clean i y hy (.inl m)
    rintro ⟨i,_,m⟩
    exact res.clean i _ hz (.inl m)
  have hx := kept x (.inl rfl) (.inr (.inl rfl))
  have hy := kept (p none x) (.inr (.inl rfl)) (.inr (.inr rfl))
  exact rail S G arc sz H even lay res hx hy (by omega) (by rw [Nat.odd_iff]; omega) size net

lemma hasEven (can : ∀ i y, Place.allowed (p none) (other p i) y ∨
    Place.allowed (p none) (other p i) (other p i y)) :
    PermDecomp G (Fintype.card (Option J) + 1) := by
  obtain ⟨a,f⟩ := Place.place _ _ can hn
  by_cases cap : Even (Fintype.card Q) ∨ Even (Fintype.card Q-3*Fintype.card J)
  · exact withCap S G arc H j hn even f cap
  exact withoutCap S G arc H j hn even f cap

end Family

end EvenLift
