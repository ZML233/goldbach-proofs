import Conjectures.ChromaticTrees.FourBranchingReconstruction.CrossMoment
import Conjectures.ChromaticTrees.FourBranchingReconstruction.Normalize

noncomputable section
namespace Cross
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs FourBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D U : Finset (Fin n)} {x y z w : Fin n} {k l : ℕ}
variable {L M N P : Multiset ℕ}
variable {R : Type} [CommRing R]

variable {a b c d : R[X]} {i j : ℕ} {μ : ℕ → R}

theorem center_X (h₁ : μ 1 = 0) : center μ X = X := by
  simp [center,mom_X,h₁]

theorem stick_jet (h₀ : μ 0 = 1) (h₁ : μ 1 = 0) (ht : G.IsTree) (w : Stick G B y l) :
    Jet (center (seq μ) (raw μ G B y)) 1 X ((↑(l-1) : R[X])*center μ (X^2)) := by
  induction w with
  | one y => simpa [raw_tip] using center_seed h₀ h₁
  | @step B z y k w h ih =>
    rw [raw_join μ ht h,raw_tip]
    have p := (seed_jet.mul ih).close μ
    rw [one_mul,center_X h₁,one_mul,center_add,center_nat,center_idem h₀,
      ← pow_two] at p
    have hk : k = k-1+1 := by have := w.pos; omega
    rw [Nat.add_sub_cancel]
    convert p using 1
    conv_lhs => lhs; rw [hk,Nat.cast_add,Nat.cast_one]
    ring

/-- A spider has one leading mark on each arm. A further mark can be placed
at the root or at one of the non-terminal vertices of an arm. -/
def crown (μ : ℕ → R) (L : Multiset ℕ) : R[X] × R[X] :=
  (X^L.card, X^(L.card+1) + (↑(L.sum-L.card) : R[X]) * X^(L.card-1)*center μ (X^2))

theorem spider_jet (h₀ : μ 0 = 1) (h₁ : μ 1 = 0) (ht : G.IsTree) (p : Spider G x A L) :
    Jet (raw μ G A x) L.card (crown μ L).1 (crown μ L).2 := by
  induction p with
  | one => simpa [raw_tip,crown] using (seed_jet (R := R))
  | @add A B y L k a b j ih =>
    have f := ih.mul (stick_jet h₀ h₁ ht b)
    rw [raw_join μ ht j]
    have eq : (↑(L.sum-L.card) : R[X])*X^(L.card-1)*X =
        (↑(L.sum-L.card) : R[X])*X^L.card := by
      by_cases h : L.card = 0
      · rw [Multiset.card_eq_zero.mp h]
        simp
      rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
    have e : k+L.sum-(L.card+1) = (L.sum-L.card)+(k-1) := by
      have := b.pos
      have := FourHub.sum_large a.pos
      omega
    simp only [crown,Multiset.card_cons,Multiset.sum_cons,e,Nat.cast_add,
      Nat.add_sub_cancel,pow_succ (X:R[X]) L.card,pow_succ (X:R[X]) (L.card+1)] at f ⊢
    convert f using 1
    linear_combination -center μ (X^2)*eq

def connect (μ : ℕ → R) (g : ℕ) (p q : R[X] × R[X]) : R[X] × R[X] :=
  (p.1 * center μ q.1, p.2 * center μ q.1 +
    p.1 * (center μ q.2 + (↑(g-1) : R[X])*center μ (X*center μ q.1)))

theorem bridge_jet (h₀ : μ 0 = 1) (ht : G.IsTree) (h : Span G A x B y U k)
    (p : Jet (raw μ G A x) i a b) (q : Jet (raw μ G B y) j c d) :
    Jet (raw μ G U x) (i+j) (a*center μ c)
      (b*center μ c + a*(center μ d + k*center μ (X*center μ c))) := by
  induction h generalizing c d with
  | direct h =>
    rw [raw_join μ ht h]
    simpa using p.mul (q.close μ)
  | @step B y U z k h s ih =>
    have e := seed_jet.mul (q.close μ)
    rw [← raw_tip μ G z,← raw_join μ ht h,one_mul,one_mul,zero_add] at e
    have v := ih e
    rw [center_idem h₀,center_add,center_idem h₀] at v
    rw [Nat.cast_add,Nat.cast_one]
    convert v using 1
    ring

theorem link (h₀ : μ 0 = 1) (ht : G.IsTree) (h : Span G A x B y U (k-1))
    (p q : R[X] × R[X])
    (u : Jet (raw μ G A x) i p.1 p.2) (v : Jet (raw μ G B y) j q.1 q.2) :
    Jet (raw μ G U x) (i+j) (connect μ k p q).1 (connect μ k p q).2 :=
  bridge_jet h₀ ht h u v

def germ (μ : ℕ → R) (d : Data) : R[X] × R[X] :=
  let a := connect μ d.g (crown μ d.b) (crown μ d.a)
  if d.star then connect μ d.h (connect μ d.k a (crown μ d.c)) (crown μ d.d)
  else connect μ d.k a (connect μ d.h (crown μ d.c) (crown μ d.d))

variable {p q : Data}

theorem layout_jet (h₀ : μ 0 = 1) (h₁ : μ 1 = 0) (ht : G.IsTree) (a : Realizes G p) :
    ∃ x, Jet (raw μ G univ x) (FourHub.arms p).card (germ μ p).1 (germ μ p).2 := by
  rcases p with ⟨s,A,B,C,D,g,k,h⟩
  cases s
  · change PathForm G A B C D g k h at a
    obtain ⟨_,_,_,_,_,_,_,x,y,z,w,P,Q,R,W,L,M,_,a,b,c,d,j,r,v⟩ := a
    have j' := link h₀ ht j (crown μ B) (crown μ A)
      (spider_jet h₀ h₁ ht b) (spider_jet h₀ h₁ ht a)
    have r' := link h₀ ht r (crown μ C) (crown μ D)
      (spider_jet h₀ h₁ ht c) (spider_jet h₀ h₁ ht d)
    have v' := link h₀ ht v (connect μ g (crown μ B) (crown μ A))
      (connect μ h (crown μ C) (crown μ D)) j' r'
    refine ⟨y,?_⟩
    simp only [FourHub.arms,Multiset.card_add]
    rw [show A.card+B.card+C.card+D.card = B.card+A.card+(C.card+D.card) by omega]
    exact v'
  · change StarForm G A B C D g k h at a
    obtain ⟨_,_,_,_,_,_,x,y,z,w,P,Q,R,W,L,M,_,a,b,c,d,j,r,v⟩ := a
    have j' := link h₀ ht j (crown μ B) (crown μ A)
      (spider_jet h₀ h₁ ht b) (spider_jet h₀ h₁ ht a)
    have r' := link h₀ ht r (connect μ g (crown μ B) (crown μ A))
      (crown μ C) j' (spider_jet h₀ h₁ ht c)
    have v' := link h₀ ht v (connect μ k (connect μ g (crown μ B) (crown μ A))
      (crown μ C)) (crown μ D) r' (spider_jet h₀ h₁ ht d)
    refine ⟨y,?_⟩
    simp only [FourHub.arms,Multiset.card_add]
    rw [Nat.add_comm A.card B.card]
    exact v'

theorem coefficients (ht : G.IsTree) (hu : H.IsTree) (hs : ∀ ν, countS G ν = countS H ν)
    (a : Realizes G p) (b : Realizes H q) (har : FourHub.arms p = FourHub.arms q)
    (μ : ℕ → R) (h₀ : μ 0 = 1) (h₁ : μ 1 = 0) :
    mom μ (germ μ p).1 = mom μ (germ μ q).1 ∧
    mom μ (germ μ p).2 = mom μ (germ μ q).2 := by
  obtain ⟨_,u⟩ := layout_jet h₀ h₁ ht a
  obtain ⟨_,v⟩ := layout_jet h₀ h₁ hu b
  rw [har] at u
  exact raw_jet ht hu hs u v

end Cross
end
