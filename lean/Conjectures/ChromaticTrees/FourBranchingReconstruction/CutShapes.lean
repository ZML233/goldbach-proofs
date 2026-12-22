import Conjectures.ChromaticTrees.FourBranchingReconstruction.CutKernel

noncomputable section
namespace FourCuts
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B C D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}

variable {d e r s : ℕ} {T J F K : Uni}

/-- Pad the polynomials by the number of vertices outside the rooted piece. -/
def Readout (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Fin n)
    (d r : ℕ) (T J : Uni) : Prop :=
  ∃ f j, Trace G A x d r f j ∧ u^(n-A.card)*f = T ∧ u^(n-A.card)*j = J

theorem lonely (G : SimpleGraph (Fin n)) (x : Fin n) :
    Readout G {x} x 0 0 0 0 := ⟨0,0,tip G x,mul_zero _,mul_zero _⟩

theorem Readout.join (ht : G.IsTree) (h : Join G A B x y)
    (p : Readout G A x d r T J) (q : Readout G B y e s F K) :
    Readout G (A ∪ B) x (d+1) (r + (s + extraLeaf e))
      (T+F+u^(n-B.card)-u^(n+1-B.card))
      (J+K+(s + if e = 1 then 1 else 0)*u^(n+1-B.card) -
        (s + (extraLeaf e : Uni) + 1)*u^(n-B.card)) := by
  obtain ⟨f,j,a,rfl,rfl⟩ := p
  obtain ⟨g,i,b,rfl,rfl⟩ := q
  have hn : A.card+B.card ≤ n := by
    simpa [card_union_of_disjoint h.dj] using card_le_univ (A ∪ B)
  have t : u^(n-(A ∪ B).card)*u^B.card = u^(n-A.card) := by
    rw [← pow_add,card_union_of_disjoint h.dj]
    congr 1
    omega
  have v : u^(n-(A ∪ B).card)*u^A.card = u^(n-B.card) := by
    rw [← pow_add,card_union_of_disjoint h.dj]
    congr 1
    omega
  have z : u^(n+1-B.card) = u^(n-B.card)*u := by
    rw [show n+1-B.card = n-B.card+1 by omega,pow_succ]
  refine ⟨_,_,Trace.join ht h a b,?_,?_⟩
  · rw [z,← t,← v]
    ring
  · rw [z,← t,← v]
    ring

theorem Readout.arm (ht : G.IsTree) (a : Stick G B y l) (h : Join G A B x y)
    (p : Readout G A x d r T J) :
    Readout G (A ∪ B) x (d+1) (r+1)
      (T+u^(n-l)-u^n) (J-2*u^(n-l)) := by
  induction a generalizing A x d r T J with
  | one y =>
    have e := Readout.join ht h p (lonely G y)
    simp only [card_singleton,extraLeaf,ite_true,ite_eq_right zero_ne_one,zero_add,
      Nat.cast_zero,Nat.cast_one,add_zero,zero_mul,Nat.add_sub_cancel] at e
    convert e using 1
    ring
  | @step B z y k a j ih =>
    have e := Readout.join ht h p (ih j (lonely G z))
    rw [card_union_of_disjoint j.dj,card_singleton,a.size,
      show n+1-(1+k) = n-k by omega,show 1+k=k+1 by omega] at e
    simp only [extraLeaf,ite_eq_right one_ne_zero,ite_true,zero_add,add_zero,
      Nat.cast_zero,Nat.cast_one] at e
    convert e using 1 <;> ring

def bank (n : ℕ) (L : Multiset ℕ) : Uni := (L.map fun j => u^(n-j)).sum

theorem bank_add (n : ℕ) (L M : Multiset ℕ) : bank n (L+M) = bank n L + bank n M := by
  simp [bank]

theorem spider (ht : G.IsTree) (a : Spider G x A L) :
    Readout G A x L.card L.card (bank n L-L.card*u^n) (-2*bank n L) := by
  induction a with
  | one => simpa [bank] using lonely G x
  | @add A B y L l a b j ih =>
    have e := Readout.arm ht b j ih
    simp only [Multiset.card_cons,bank,Multiset.map_cons,Multiset.sum_cons,
      Nat.cast_add,Nat.cast_one] at e ⊢
    convert e using 1 <;> ring

theorem Readout.tunnel (ht : G.IsTree) (h : Span G A x B y U k)
    (p : Readout G A x d r T J) (q : Readout G B y e s F K) (he : 1 ≤ e) :
    Readout G U x (d+1) (r+s)
      (T+F+u^(n-B.card-k)-u^(n+1-B.card))
      (J+K+(s + if e = 1 then 1 else 0)*u^(n+1-B.card) -
        (s+1 : Uni)*u^(n-B.card-k)) := by
  induction h generalizing e F K with
  | direct h =>
    simpa [extraLeaf,show e ≠ 0 by omega] using Readout.join ht h p q
  | @step B y U z k h l ih =>
    have a := Readout.join ht h (lonely G z) q
    simp only [extraLeaf,ite_eq_right (show e ≠ 0 by omega),zero_add,add_zero,
      Nat.cast_zero] at a
    have b := ih a (by decide)
    rw [card_union_of_disjoint h.dj,card_singleton,
      show n+1-(1+B.card) = n-B.card by omega,
      show n-(1+B.card)-k = n-B.card-(k+1) by omega,
      ite_eq_left (Eq.refl (1:ℕ))] at b
    convert b using 1 <;> ring

theorem Readout.span (ht : G.IsTree) (h : Span G A x B y U (k-1)) (hk : 0 < k)
    (p : Readout G A x d r T J) (q : Readout G B y e s F K) (he : 2 ≤ e) :
    Readout G U x (d+1) (r+s)
      (T+F+u^(n+1-(B.card+k))-u^(n+1-B.card))
      (J+K+s*u^(n+1-B.card) - (s+1 : Uni)*u^(n+1-(B.card+k))) := by
  have a := Readout.tunnel ht h p q (by omega)
  rw [ite_eq_right (show e ≠ 1 by omega),add_zero,
    show n-B.card-(k-1) = n+1-(B.card+k) by omega] at a
  exact a

end FourCuts
end
