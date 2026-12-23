import Conjectures.TriangleLogSaving.By12.Tournament

noncomputable section
namespace BY
open scoped Classical
open Finset

abbrev Lab (r : ℕ) :=
  ((Fin r → Bit) × (Fin r → Bit)) × ((Fin r → Bit) × (Fin r → Bit))
variable {r k m n d : ℕ} {I : Type} [Fintype I]
def sizeD (r : ℕ) : ℕ := 4^r

def arc (u v : Lab r) : Bit :=
  ∑ t : Fin r, (u.2.1 t * (u.1.1 t + v.1.1 t) + u.2.2 t * (u.1.2 t + v.1.2 t))

def touch (u v : Lab r) : Bit := arc u v + arc v u
def node (u : Lab r) : Bit :=
  ∑ t : Fin r, (u.2.1 t * u.1.2 t + u.2.2 t * (u.1.1 t + u.1.2 t))

def active (v : I → Lab r) : Prop := ∃ i j, touch (v i) (v j) ≠ 0
def freq (v : I → Lab r) (u : Lab r) :=
  (univ.filter fun i => v i = u).card
def neigh (v : I → Lab r) (u : Lab r) :=
  (univ.filter fun i => touch u (v i) ≠ 0).card
def witness (v : I → Lab r) (m : ℕ) : Prop :=
  ∃ u : Lab r, 2*m ≤ freq v u ∧ m ≤ neigh v u
def freeSet (H : Finset (Lab r)) : Prop := ∀ u ∈ H, ∀ v ∈ H, touch u v = 0

def word (v : I → Lab r) (q : I → ℕ) : ℝ :=
  ch (∑ i, (node (v i) + ∑ j, (a (q i) (q j) : Bit) * arc (v i) (v j)))

abbrev Pick (P : Finset ℕ) (s : ℕ) := Fin s ↪ ↥P
def mass (P : Finset ℕ) (s : ℕ) : ℝ := Fintype.card (Pick P s)
def corr (P : Finset ℕ) (v : Fin k → Lab r) : ℝ :=
  (∑ q : Pick P k, word v fun i => (q i).val) / mass P k
def expense (P : Finset ℕ) (v : Fin k → Lab r) : ℝ :=
  if active v then |corr P v| else 0

def chi (a b : ℕ) : ℝ := (jacobiSym (a : ℤ) b : ℝ)
def sf (N : ℕ) := (Icc 1 N).filter fun i => Odd i ∧ Squarefree i
def Sieve : Prop := ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
  ∀ N : ℕ, 1 ≤ N → ∀ z : ℕ → ℝ,
    (∑ b ∈ sf N, (∑ a ∈ sf N, z a * chi a b)^2) ≤
      C * (N:ℝ)^(1+δ) * ∑ a ∈ sf N, (z a)^2
def mulPick {P : Finset ℕ} (x : Pick P m) : ℕ := ∏ i, (x i).val
def away {P : Finset ℕ} {l : ℕ} (x : Pick P m) (y : Pick P l) :=
  ∀ i j, x i ≠ y j
def bil {P : Finset ℕ} (x y : Pick P m) : ℝ := chi (mulPick x) (mulPick y)
def bounded {X : Type} (f : X → ℝ) := ∀ x, |f x| ≤ 1
def boxSum {P : Finset ℕ} {m : ℕ} (f g h : Pick P m → ℝ) : ℝ :=
  ∑ y : Pick P m, h y *
    ∑ x : Pick P m, ∑ z : Pick P m,
      if away x z then (f x * bil x y) * (g z * bil z y) else 0

abbrev Layout (m d : ℕ) := (Fin m ⊕ Fin m) ⊕ (Fin m ⊕ Fin d)
def lay {P : Finset ℕ} (x z y : Pick P m) (t : Pick P d) : Layout m d → ↥P :=
  Sum.elim (Sum.elim x z) (Sum.elim y t)
def arranged (v : Layout m d → Lab r) : Prop :=
  ∃ u : Lab r, (∀ i, v (.inl i) = u) ∧ ∀ j, touch u (v (.inr (.inl j))) ≠ 0

def Energy (P : Finset ℕ) (m : ℕ) (A : ℝ) : Prop :=
  ∀ f : Pick P m → ℝ, bounded f →
   (∑ y : Pick P m, (∑ x : Pick P m, f x * bil x y)^2) ≤ A

def Cancel (n k r : ℕ) (R : ℝ) : Prop :=
  ∀ (v : Fin k → Lab r) (m : ℕ), 1 ≤ m → witness v m →
    |corr (Q n) v| ≤ ((m:ℝ) * R)^(2*m)

end BY
end
