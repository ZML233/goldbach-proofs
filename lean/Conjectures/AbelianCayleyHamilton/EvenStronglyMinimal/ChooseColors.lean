import Conjectures.AbelianCayleyHamilton.EvenStronglyMinimal.Script

namespace EvenLift
open Equiv Finset
open scoped Fin.CommRing

namespace Net.Script
open Colors HamOdd.Thin
variable {Q I : Type} [Fintype I] {P : Perm Q} {U : Finset Q}
  {p : I → Perm Q} {a : I → Q} {L : List Q} {r : Q} {wrap : Prop}
  (D : Script P p a U wrap L)

def hit (P : Perm Q) (L : List Q) (wrap : Prop) (q : Q) (t : ℕ) :=
  ∃ j, ∃ h : j < L.length, Incident P L[j] q ∧ point wrap L.length j = t

def task (P : Perm Q) (p : I → Perm Q) (a : I → Q) (L : List Q) (wrap : Prop) (u v : ℕ) :=
  ∃ i, hit P L wrap (a i) u ∧ hit P L wrap (p i (p i (a i))) v

include D
lemma unique {q u v} (hq : markedCol p a q)
    (h : hit P L wrap q u) (g : hit P L wrap q v) : u=v := by
  obtain ⟨j,hj,t,rfl⟩ := h
  obtain ⟨k,hk,s,rfl⟩ := g
  have e := D.frame.sparse q hq _ (D.mem _ (List.getElem_mem hj))
    _ (D.mem _ (List.getElem_mem hk)) t s
  rw [D.distinct.getElem_inj_iff.mp e]

lemma unequal {i u v} (h : hit P L wrap (a i) u)
    (g : hit P L wrap (p i (p i (a i))) v) : u≠v := by
  obtain ⟨j,hj,t,rfl⟩ := h
  obtain ⟨k,hk,s,rfl⟩ := g
  have ne : j≠k := by
    rintro rfl
    have ac := (D.frame.shape i).ac
    have far := (D.frame.frame.good i).2
    simp only [Place.Far,P.eq_symm_apply,ne_eq] at far
    unfold Incident at t s
    grind only
  intro e
  by_cases hw : wrap
  · apply D.apart hw j k hj hk _ i t s
    unfold point at e
    split_ifs at e <;> omega
  simp [point,hw,ne] at e

lemma isolated (big : 3 ≤ Fintype.card I) {i k u z}
    (h : hit P L wrap (a i) u) (g : hit P L wrap (a k) z) :
    ¬near (Colors.slots wrap L.length) u z := by
  obtain ⟨j,hj,t,rfl⟩ := h
  obtain ⟨l,hl,s,rfl⟩ := g
  have dist {x y} (hx : x < L.length) (hy : y < L.length) {e f : I}
      (u : Incident P L[x] (a e)) (v : Incident P L[y] (a f)) : x+1 ≠ y := by
    rintro rfl
    have ne : L[x] ≠ L[x+1] := fun m => (Nat.ne_of_lt (Nat.lt_succ_self _))
      (D.distinct.getElem_inj_iff.mp m)
    exact D.frame.isolated big (D.mem _ (List.getElem_mem hx))
      (D.mem _ (List.getElem_mem hy)) ne u v (D.pair x hy)
  have d := dist hj hl t s
  have e := dist hl hj s t
  by_cases hw : wrap
  · obtain ⟨h₁,h₂⟩ := D.ends hw big _ _ hj t
    obtain ⟨h₃,h₄⟩ := D.ends hw big _ _ hl s
    simp only [near,point,Colors.slots,if_pos hw]
    split_ifs <;> omega
  simp only [near,point,Colors.slots,hw,false_and,ite_false]
  omega

lemma limit (small : Fintype.card I < 3)
    (i j u v x y) (h : task P p a L wrap i j) (g : task P p a L wrap u v)
    (k : task P p a L wrap x y) :
    (i=u ∧ j=v) ∨ (i=x ∧ j=y) ∨ (u=x ∧ v=y) := by
  classical
  obtain ⟨b,h1,h2⟩ := h
  obtain ⟨c,g1,g2⟩ := g
  obtain ⟨d,k1,k2⟩ := k
  have mk (q) : markedCol p a (p q (p q (a q))) := ⟨q,mem_univ _,.inr (.inr rfl)⟩
  by_cases e : b=c
  · subst c
    exact .inl ⟨D.unique (markA _ _ _) h1 g1,D.unique (mk _) h2 g2⟩
  by_cases f : b=d
  · subst d
    exact .inr (.inl ⟨D.unique (markA _ _ _) h1 k1,D.unique (mk _) h2 k2⟩)
  by_cases z : c=d
  · subst d
    exact .inr (.inr ⟨D.unique (markA _ _ _) g1 k1,D.unique (mk _) g2 k2⟩)
  have hcard := card_le_univ ({b,c,d} : Finset I)
  simp [e,f,z] at hcard
  omega

lemma moves :
    ∃ F, spread (Colors.slots wrap L.length) F ∧
      ∀ i j, task P p a L wrap i j → splitAt F i j := by
  by_cases big : 3 ≤ Fintype.card I
  · let F (t : ℕ) := ∃ k, hit P L wrap (a k) t
    refine ⟨F,?_,?_⟩
    · rintro u v ⟨i,hu⟩ ⟨k,hv⟩
      exact D.isolated big hu hv
    rintro t s ⟨i,h,g⟩
    refine ⟨?_,fun _ => .inl ⟨i,h⟩⟩
    rintro ⟨_,k,m⟩
    obtain ⟨j,hj,z,rfl⟩ := m
    obtain ⟨l,hl,u,eq⟩ := g
    obtain rfl : l=j := by
      by_cases hw : wrap
      · obtain ⟨h₁,h₂⟩ := D.ends hw big _ _ hj z
        unfold point at eq
        split_ifs at eq <;> omega
      simpa [point,hw] using eq
    exact D.frame.noAC big k i z u
  apply few D.size _ _ (D.limit (by omega))
  rintro i j ⟨k,u,v⟩
  have bnd (q : Q) (t : ℕ) (h : hit P L wrap q t) : t < Colors.slots wrap L.length := by
    obtain ⟨x,hx,_,rfl⟩ := h
    exact Colors.lt D.length hx
  exact ⟨bnd _ _ u,bnd _ _ v,D.unequal u v⟩

def close (a b : ℤ) := a-b=1 ∨ a-b= -1 ∨ a-b=2 ∨ a-b= -2

lemma choose [DecidableEq Q] :
    ∃ (F : ℕ → Prop) (paint : Q → ℤ),
      spread (Colors.slots wrap L.length) F ∧
      (∀ j (hj : j < L.length), paint L[j] = walk wrap L.length F j) ∧
      ∀ i e, e ∈ L → Incident P e (a i) → ∀ f, f ∈ L →
        Incident P f (p i (p i (a i))) → close (paint e) (paint f) := by
  obtain ⟨F,hF,tasks⟩ := D.moves
  let f := walk wrap L.length F
  let paint (x) := f (L.idxOf x)
  have atEdge (j) (hj : j < L.length) : paint L[j] = f j := by
    unfold paint
    rw [D.distinct.idxOf_getElem]
  refine ⟨F,paint,hF,atEdge,?_⟩
  intro i e he ae g hg cg
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem he
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hg
  rw [atEdge _ hj,atEdge _ hk]
  exact Colors.dist (tasks _ _ ⟨i,⟨j,hj,ae,rfl⟩,⟨k,hk,cg,rfl⟩⟩)

end Net.Script

end EvenLift
