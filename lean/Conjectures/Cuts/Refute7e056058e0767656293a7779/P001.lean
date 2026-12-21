import Mathlib

/-!
Finite probabilities for a two-colour diagonal Ramsey bound on triples.
The mathematical strategy is inspired by the AI-generated manuscript submitted
by Ryan Alweiss, Hexagon 2612.02598v2. We work only at powers of two.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

structure Prob (α : Type) [Fintype α] where
  w : α → ℝ
  nn : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Prob
variable {α β : Type} [Fintype α] [Fintype β]
variable {I V : Type} [Fintype I] [Fintype V]

def avg (P : Prob α) (f : α → ℝ) : ℝ := ∑ x, P.w x * f x

def mass (P : Prob α) (A : α → Prop) : ℝ := P.avg (fun x => if A x then 1 else 0)

def dom (P : Prob α) (b : ℝ) (Q : Prob α) : Prop :=
  ∀ x, P.w x ≤ Real.exp b * Q.w x

def ac (P Q : Prob α) : Prop := ∀ x, Q.w x = 0 → P.w x = 0

def map (P : Prob α) (f : α → β) : Prob β where
  w := fun b => ∑ a, if f a = b then P.w a else 0
  nn := fun _ => sum_nonneg fun a _ => by split; exact P.nn a;exact le_rfl
  total := by rw [sum_comm];simpa using P.total

def prod (P : Prob α) (Q : Prob β) : Prob (α × β) where
  w x := P.w x.1 * Q.w x.2
  nn x := mul_nonneg (P.nn _) (Q.nn _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,Q.total,mul_one,P.total]

def pi [DecidableEq I] (π : I → Prob V) : Prob (I → V) where
  w x := ∏ i, (π i).w (x i)
  nn x := prod_nonneg fun i _ => (π i).nn _
  total := by
    rw [← Fintype.prod_sum (fun i : I => (π i).w)]
    simp only [Prob.total,prod_const_one]

def marg [DecidableEq I] (Q : Prob (I → V)) (i : I) : Prob V :=
  Q.map (fun x => x i)

def res [DecidableEq I] (Q : Prob (I → V)) (S : Finset I) : Prob (↥S → V) :=
  Q.map (fun x i => x i)

def within [DecidableEq I] (Q : Prob (I → V)) (S : Finset I) (x : I → V) : ℝ :=
  Q.mass (fun y => ∀ i ∈ S, y i = x i)

def pairMass (P : Prob V) (E : V → V → Prop) : ℝ :=
  (P.prod P).mass (fun z => E z.1 z.2)

end Prob

def Depends {I V β : Type} (S : Finset I) (h : (I → V) → β) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → h x = h y

def KL {α : Type} [Fintype α] (P Q : Prob α) : ℝ :=
  P.avg (fun x => Real.log (P.w x / Q.w x))

def scopeKL {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    (P Q : Prob (I → V)) (S : Finset I) : ℝ :=
  P.avg (fun x => Real.log (P.within S x / Q.within S x))

def scN (p j : ℕ) : ℕ := 2^(p^j)
def sc (p j : ℕ) : ℝ := scN p j
def dCost (p k : ℕ) : ℝ := sc p 5 ^ k
def rCost (p k : ℕ) : ℝ := sc p 900 ^ k

variable {V : Type}

def PairOK (E : V → V → Prop) : Prop :=
  (∀ x, ¬ E x x) ∧ ∀ x y, E x y → E y x

def Clique {a : ℕ} (c : Finset V → Bool) (b : Bool) (E : V → V → Prop)
    (x : Fin a → V) : Prop :=
  Function.Injective x ∧ (∀ i j, i ≠ j → E (x i) (x j)) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → c {x i,x j,x k} = b

def Full (x y : V) : Prop := x ≠ y

def Avoid (c : Finset V → Bool) (b : Bool) (n : ℕ) : Prop :=
  ∀ x : Fin n → V, ¬ Clique c b Full x

def HasSplit {V : Type} [Fintype V] (p : ℕ) : Prop :=
  ∃ rare : ℕ → Prob V → (V → V → Prop) → Prop,
    (∀ μ, rare p μ Full) ∧
    (∀ μ E, PairOK E → rare 1 μ E → μ.pairMass E ≤ (sc p 3)⁻¹) ∧
    ∀ (k q : ℕ), 1 ≤ k → k < p → 1 ≤ q → q ≤ (2^p)^p →
    ∀ (π : Prob V) (E : Fin q → V → V → Prop),
      (∀ j, PairOK (E j)) → (∀ j, rare (k+1) π (E j)) →
      ∃ (μ : Prob V) (B : Fin q → Fin (2^p) → V → V → Prop),
        (∀ j l, PairOK (B j l)) ∧ (∀ j l, rare k μ (B j l)) ∧
        (∀ ν : Prob V, ν.dom (rCost p k) μ → ν.dom (rCost p (k+1)) π) ∧
        ∀ ν : Prob V, ν.dom (rCost p k) μ → ∀ j,
          ν.pairMass (fun x y => E j x y ∧ ¬ ∃ l, B j l x y) ≤ (sc p 3)⁻¹

def Splitting : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ (V : Type) [Fintype V] [Nonempty V],
    2^p ≤ Fintype.card V → ∀ c : Finset V → Bool,
      Avoid c false (2^p) → Avoid c true (2^p) → HasSplit (V:=V) p

def Growth : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ c : Finset (Fin (2^(scN p 1000))) → Bool,
    ∃ S : Finset (Fin (2^(scN p 1000))), S.card = 2^p ∧ ∃ b,
    ∀ e : Finset (Fin (2^(scN p 1000))), e ⊆ S → e.card = 3 → c e = b

end R3

end

/-!
A single split in the refinement argument of Hexagon 2612.02598v2, Sections 8–12.
Each class has n permanent role slots with a labels per slot. The complement
of the occupied slots supplies the future positions, including four reserve
positions. In particular promotion does not change the coordinate type.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

abbrev Role (q n : ℕ) := Fin q × Fin n
abbrev Tag (q n a : ℕ) := Role q n × Fin a
abbrev Pos (q n a : ℕ) := Tag q n a ⊕ Fin 4
abbrev Gate (q n a : ℕ) (V : Type) := Tag q n a → V → V → Prop

def fstY (q n a : ℕ) : Pos q n a := Sum.inr 0

variable {q n a : ℕ} {V : Type}

def old (a : ℕ) (A : Finset (Role q n)) : Finset (Pos q n a) :=
  (A ×ˢ (univ : Finset (Fin a))).image Sum.inl

def future (a : ℕ) (A : Finset (Role q n)) : Finset (Pos q n a) :=
  univ \ old a A

def copy (S : Finset (Role q n)) (rep : Role q n → Fin a) (u : Tag q n a) : Tag q n a :=
  if u.1 ∈ S then (u.1,rep u.1) else u

def relabel (A S : Finset (Role q n)) (rep : Role q n → Fin a)
    (sel : Option (Pos q n a)) (i : Pos q n a) : Pos q n a :=
  if i ∈ future a A then sel.getD i else Sum.map (copy S rep) id i

def putGate (gate : Gate q n a V) (r : Role q n) (G : V → V → Prop) : Gate q n a V :=
  fun t => if t.1 = r then G else gate t

def hardOne (c : Finset V → Bool) (E : Fin q → V → V → Prop)
    (A C : Finset (Role q n)) (gate : Gate q n a V) (z : Tag q n a → V) (y : V) : Prop :=
  (∀ r ∈ A, ∀ i, E r.1 (z (r,i)) y) ∧
  (∀ r ∈ A, ∀ i, gate (r,i) (z (r,i)) y) ∧
  (∀ r ∈ A, ∀ s ∈ A, r ≠ s → r.1 = s.1 → ∀ i j,
    E r.1 (z (r,i)) (z (s,j)) ∧ c {z (r,i),z (s,j),y} = false) ∧
  (∀ r ∈ A, ∀ s ∈ A, ∀ u ∈ A, r ≠ s → r ≠ u → s ≠ u →
    r.1 = s.1 → r.1 = u.1 → ∀ i j k, c {z (r,i),z (s,j),z (u,k)} = false) ∧
  (∀ r ∈ C, ∀ i j, i ≠ j → E r.1 (z (r,i)) (z (r,j)) ∧ c {z (r,i),z (r,j),y} = true) ∧
  ∀ r ∈ C, ∀ i j k, i ≠ j → i ≠ k → j ≠ k → c {z (r,i),z (r,j),z (r,k)} = true

def hard (c : Finset V → Bool) (E : Fin q → V → V → Prop)
    (A C : Finset (Role q n)) (gate : Gate q n a V) (x : Pos q n a → V) : Prop :=
  ∀ y ∈ future a A, hardOne c E A C gate (x ∘ Sum.inl) (x y)

end R3

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3

def Mask {α : Type} (h : α → ℝ) := ∀ x, 0 ≤ h x ∧ h x ≤ 1
abbrev Fac (I V : Type) := Finset I → (I → V) → ℝ
variable {I V : Type}

def pairs (S : Finset I) := S.powersetCard 2
def triples (S : Finset I) := S.powersetCard 3
def mulF (K : Fac I V) (E : Finset (Finset I)) (x : I → V) := ∏ e ∈ E, K e x
def kg (K : Fac I V) (S : Finset I) := mulF K (pairs S)
def maskOne (e : Finset I) (u : I → V → ℝ) (x : I → V) := ∏ i ∈ e, u i (x i)
def SimpleScopes (E T : Finset (Finset I)) : Prop :=
  (∀ e ∈ E, e.card = 2) ∧ (∀ f ∈ T, f.card = 3 ∧ pairs f ⊆ E)
def BoundedFac (K : Fac I V) (E : Finset (Finset I)) (L : ℝ) : Prop :=
  ∀ e ∈ E, Depends e (K e) ∧ ∀ x, 0 ≤ K e x ∧ K e x ≤ Real.exp L

variable [Fintype I] [DecidableEq I] [Fintype V]

def KU (ν : I → Prob V) (K : Fac I V) (e : Finset I) (lam H : ℝ) : Prop :=
  ∀ u : I → V → ℝ, (∀ i ∈ e, Mask (u i)) →
    (Prob.pi ν).avg (fun x => K e x * maskOne e u x) ≤
      lam * (∏ i ∈ e, (ν i).avg (u i)) + Real.exp (-H)

def FU (ν : I → Prob V) (K F : Fac I V) (f : Finset I) (lam B H : ℝ) : Prop :=
  ∀ (u : I → V → ℝ) (v : Fac I V), (∀ i ∈ f, Mask (u i)) →
    (∀ e ∈ pairs f, Depends e (v e) ∧ Mask (v e)) →
    (Prob.pi ν).avg (fun x => kg K f x * F f x * maskOne f u x * kg v f x) ≤
      lam * (Prob.pi ν).avg (fun x => kg K f x * maskOne f u x * kg v f x) +
        Real.exp (-B) * (∏ i ∈ f, (ν i).avg (u i)) + Real.exp (-H)

end R3

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Count

variable {I V : Type}

def inside (E : Finset (Finset I)) (S : Finset I) := E.filter (· ⊆ S)
def incident (E : Finset (Finset I)) (C : Finset I) := E.filter fun e => ¬ Disjoint e C

def vw (K F : Fac I V) (E T : Finset (Finset I)) (x : I → V) : ℝ :=
  mulF K E x * mulF F T x

def view (K F : Fac I V) (E T : Finset (Finset I)) (S : Finset I) :=
  vw K F (inside E S) (inside T S)

structure Budget where
  δ : ℝ
  L : ℝ
  D : ℝ
  B : ℝ
  H : ℝ

variable [Fintype I] [DecidableEq I] [Fintype V]

structure Legal (P : Budget) (ν : I → Prob V) (K F : Fac I V)
    (S : Finset I) (E T : Finset (Finset I)) : Prop where
  scope : SimpleScopes E T
  edges : E ⊆ pairs S
  faces : T ⊆ triples S
  capK : BoundedFac K E P.L
  capF : BoundedFac F T P.D
  ku : ∀ e ∈ E, KU ν K e (1+P.δ) P.H
  fu : ∀ f ∈ T, FU ν K F f (1+P.δ) P.B P.H

def Probe {α : Type} [Fintype α] (A : Prob α) (X : α → I → V)
    (ν : I → Prob V) (S : Finset I) : Prop :=
  ∀ u : I → V → ℝ, A.avg (fun a => ∏ i ∈ S, u i (X a i)) = ∏ i ∈ S, (ν i).avg (u i)

def left (i : I) := (i,false)
def right (C : Finset I) (i : I) := (i,decide (i ∈ C))

def doubled (C S : Finset I) := S.image left ∪ S.image (right C)
def twin (C : Finset I) (E : Finset (Finset I)) :=
  E.image (Finset.image left) ∪ E.image (Finset.image (right C))

end R3.Count

end

/-! Finite surviving paths for Sections 5–7 of Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset
namespace R3

structure PathBundle (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] where
  Ω : Type
  [fin : Fintype Ω]
  w : Ω → ℝ
  pos : ∀ z, 0 < w z
  Q : Ω → Prob (I → V)
  single : Ω → I → V → ℝ
  edge : Ω → Fac I V

instance PathBundle.instFin {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
    (B : PathBundle I V) : Fintype B.Ω := B.fin

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

namespace PathBundle

def wsum (B : PathBundle I V) : ℝ := ∑ z, B.w z

def xi (B : PathBundle I V) (x : I → V) : ℝ := ∑ z, B.w z * (B.Q z).w x

def lik (B : PathBundle I V) (E : Finset (Finset I)) (z : B.Ω) (x : I → V) : ℝ :=
  (∏ i, B.single z i (x i)) * mulF (B.edge z) E x

def Masks (B : PathBundle I V) (E : Finset (Finset I)) : Prop :=
  (∀ z i, Mask (B.single z i)) ∧
  (∀ z, BoundedFac (B.edge z) E 0) ∧
  (∀ x, ∑ z, B.lik E z x ≤ 1)

def Dom (B : PathBundle I V) (P : Prob (I → V)) (E : Finset (Finset I)) : Prop :=
  ∀ z x, B.w z * (B.Q z).w x ≤ B.lik E z x * P.w x

end PathBundle

def PairPower (Q : Prob (I → V)) (e : Finset I) (d : I → ℝ) (c : ℝ) : Prop :=
  ∀ i j, i ≠ j → e = {i,j} → ∀ A B : V → Prop,
    Q.mass (fun x => A (x i) ∧ B (x j)) ≤
      c * ((Q.marg i).mass A) ^ (1-d i) * ((Q.marg j).mass B) ^ (1-d j)

def RectPower (ν : I → Prob V) (K : Fac I V) (e : Finset I)
    (d : I → ℝ) (c : ℝ) : Prop :=
  ∀ i j, i ≠ j → e = {i,j} → ∀ A B : V → Prop,
    (Prob.pi ν).avg (fun x => if A (x i) ∧ B (x j) then K e x else 0) ≤
      c * ((ν i).mass A) ^ (1-d i) * ((ν j).mass B) ^ (1-d j)

def expMonitor (t ρ τ : ℝ) : ℝ :=
  Real.log (32*(t+1)^2/τ) / (ρ/20000)

def expCost (t ρ τ : ℝ) : ℝ := (10*t^2+t+2)*expMonitor t ρ τ

def expAmount (t b ρ τ : ℝ) : ℝ :=
  let C := expMonitor t ρ τ
  let B := b + expCost t ρ τ
  let N := 4*B/ρ
  let M := (1+ρ/10000)*N + t^2*C
  b+C+2*M+N*(2*B+Real.log (10000/ρ))+1

structure ExpInput (π : I → Prob V) (P : Prob (I → V)) (E : Finset (Finset I))
    (S₀ S : Finset I) (H W : I → (I → V) → ℝ) (d : I → ℝ) (t b c ρ τ δ K : ℝ) : Prop where
  ht : 1 ≤ t
  size : (Fintype.card I : ℝ) ≤ t
  hb : 1 ≤ b
  hr : 0 < ρ
  hr' : ρ < 1/100
  hs : 0 < τ
  hs' : τ < 1/100
  hd : 0 < δ
  hd' : δ ≤ 1
  deficits : ∀ i, δ ≤ d i ∧ d i ≤ ρ/1000
  hk : 1 ≤ K
  scopes : ∀ e ∈ E, e.card = 2 ∧ e ⊆ S₀
  cap : P.dom b (Prob.pi π)
  tilt : ∃ f : (I → V) → ℝ, Depends S₀ f ∧ ∀ x, P.w x = (Prob.pi π).w x * f x
  cuts : ∀ v ∈ S, Depends (univ.erase v) (W v) ∧ (Prob.pi π).avg (W v) ≤ 8 ∧
    ∀ x, 0 ≤ H v x ∧ 0 ≤ W v x ∧
      P.w x ≤ Real.exp c * H v x * (Prob.pi π).w x * W v x

structure ExpOutput (π : I → Prob V) (P : Prob (I → V)) (E : Finset (Finset I))
    (S₀ S : Finset I) (H : I → (I → V) → ℝ) (d : I → ℝ) (t b c ρ τ δ K : ℝ)
    (B : PathBundle I V) : Prop where
  masks : B.Masks E
  lower : 1-τ-8*(S.card:ℝ)/K ≤ B.wsum
  exactLaw : ∀ z x, B.w z * (B.Q z).w x = B.lik E z x * P.w x
  fixed : ∀ z i, i ∉ S₀ → B.single z i = (fun _ => 1) ∧ (B.Q z).marg i = π i
  prob : ∀ z, Real.exp (-(expAmount t b ρ τ / δ)) ≤ B.w z
  marginal : ∀ z i, ((B.Q z).marg i).dom (expAmount t b ρ τ / d i) (π i)
  power : ∀ z, ∀ e ∈ E, PairPower (B.Q z) e d (1+ρ)
  cap : ∀ z, (B.Q z).dom (b+expCost t ρ τ) (Prob.pi (B.Q z).marg)
  transfer : ∀ z x, (B.Q z).w x * (Prob.pi π).w x ≤
      Real.exp (expCost t ρ τ) * P.w x * (Prob.pi (B.Q z).marg).w x
  cuts : ∀ z, ∀ v ∈ S, ∃ U : (I → V) → ℝ, Depends (univ.erase v) U ∧
      (Prob.pi (B.Q z).marg).avg U ≤ K ∧ ∀ x, 0 ≤ U x ∧
        (B.Q z).w x ≤ Real.exp (c+expCost t ρ τ) * H v x *
          (Prob.pi (B.Q z).marg).w x * U x

end R3

end

/-! Finite one-block optimization. See §§3 and 4 of the AI-generated
manuscript submitted by Ryan Alweiss, Hexagon 2612.02598v2.
The auxiliary comparison uses a sum of absolute deviations. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def tv (P Q : Prob (I → V)) (S : Finset I) : ℝ :=
  ∑ z, |(P.res S).w z - (Q.res S).w z|

def kernel (Q : Prob (I → V)) (S : Finset I) (x : I → V) : ℝ :=
  Q.within S x / ∏ i ∈ S, (Q.marg i).w (x i)

def mutInfo (Q : Prob (I → V)) (S : Finset I) : ℝ := Q.avg (fun x => Real.log (kernel Q S x))

def TC (Q : Prob (I → V)) : ℝ := KL Q (Prob.pi Q.marg)

def Price (π : I → Prob V) (e : Finset I) (c : ℝ) (b : I → ℝ)
    (M : (I → V) → ℝ) : Prop :=
  ∀ P : Prob (I → V), P.ac (Prob.pi π) → (∀ x, 0 < P.w x → 0 < M x) →
    c * P.avg (fun x => Real.log (M x)) ≤
      c * mutInfo P e + ∑ i ∈ e, b i * KL (P.marg i) (π i)

def rebase (π σ : I → Prob V) (e : Finset I) (c : ℝ) (b : I → ℝ)
    (M : (I → V) → ℝ) (x : I → V) : ℝ :=
  M x * Real.exp (-(∑ i ∈ e, b i / c * Real.log ((σ i).w (x i) / (π i).w (x i))))

structure OptProblem (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] where
  future : Finset I
  hard : (I → V) → Prop
  π : I → Prob V
  α : I → ℝ
  L : Finset I → ℝ
  t : ℕ
  β : ℝ
  g : ℝ
  η : ℝ
  γ : ℝ
  ω : ℝ
  targets : Finset (Finset I)
  T : Finset I → Prob (I → V)

namespace OptProblem

variable (A : OptProblem I V)

def old : Finset I := univ \ A.future
def allowed (S : Finset I) : Prop := (S ∩ A.future).card ≤ 1
def edges : Finset (Finset I) := (pairs univ).filter A.allowed
def faces : Finset (Finset I) := (triples univ).filter A.allowed
def scopes : Finset (Finset I) := A.edges ∪ univ.image (fun i : I => ({i} : Finset I))
def c (e : Finset I) : ℝ := if e ⊆ A.old then A.β - A.g else A.β
def b (i : I) : ℝ := A.α i / A.t
def prior : Prob (I → V) := Prob.pi A.π
def penalty (Q : Prob (I → V)) : ℝ := A.ω * ∑ e ∈ A.targets, tv Q (A.T e) e
def u₀ : ℝ := 20 * (A.t:ℝ)^2 * A.ω

structure Good : Prop where
  size : Fintype.card I + 1 ≤ A.t
  futures : 2 ≤ A.future.card
  beta : 0 < A.β ∧ A.β < 1/4
  gap : 0 < A.g ∧ A.g < A.β/2
  small : ∀ i, 0 < A.α i ∧ A.α i < A.β/2
  eta : 0 < A.η ∧ A.η < 1/10
  refresh_rate : 0 < A.γ ∧ A.γ < 1/10
  omega : 0 ≤ A.ω
  caps : ∀ e ∈ A.edges, 0 ≤ A.L e
  target_sub : A.targets ⊆ A.edges
  feasible : ∃ x, 0 < A.prior.w x ∧ A.hard x
  paste : ∀ x, (∀ y ∈ A.future, ∃ z, A.hard z ∧
    ∀ i ∈ insert y A.old, z i = x i) → A.hard x

def template (M : Fac I V) : Prop :=
  ∀ e ∈ A.edges, Depends e (M e) ∧
    (∀ x, 0 ≤ M e x ∧ M e x ≤ Real.exp (A.L e)) ∧ Price A.π e (A.c e) A.b (M e)

def field (H : Fac I V) : Prop :=
  ∀ S ∈ A.scopes, Depends S (H S) ∧ Mask (H S)

def norm (H : Fac I V) : ℝ := A.prior.avg (mulF H A.scopes)
def logH (H : Fac I V) (x : I → V) : ℝ := ∑ S ∈ A.scopes, Real.log (H S x)
def admissible (Q : Prob (I → V)) (H : Fac I V) : Prop :=
  A.field H ∧ 0 < A.norm H ∧ ∀ x, 0 < Q.w x → ∀ S ∈ A.scopes, 0 < H S x

def score (Q : Prob (I → V)) (H : Fac I V) : ℝ :=
  Q.avg (A.logH H) - (1-A.η) * Real.log (A.norm H)
def G₀ (Q : Prob (I → V)) : ℝ := sSup {r | ∃ H, A.admissible Q H ∧ r = A.score Q H}
def D₀ (Q : Prob (I → V)) : ℝ := KL Q A.prior
def residual (Q : Prob (I → V)) : ℝ := A.D₀ Q - A.G₀ Q

def charge (M : Fac I V) (x : I → V) : ℝ := ∑ e ∈ A.edges, A.c e * Real.log (M e x)

def valueAt (Q : Prob (I → V)) (M : Fac I V) (r : ℝ) : ℝ :=
  A.D₀ Q - (1-A.β)*r - (∑ i, (A.β-A.α i) * KL (Q.marg i) (A.π i)) -
    Q.avg (A.charge M)

def energy (Q : Prob (I → V)) (M : Fac I V) : ℝ := A.valueAt Q M (A.G₀ Q)
end OptProblem

structure OptTrial (A : OptProblem I V) where
  Q : Prob (I → V)
  M : Fac I V
  ac : Q.ac A.prior
  hard : ∀ x, 0 < Q.w x → A.hard x
  price : A.template M
  pos : ∀ x, 0 < Q.w x → ∀ e ∈ A.edges, 0 < M e x

structure OptResult (A : OptProblem I V) extends OptTrial A where
  good : A.Good
  H : Fac I V
  adm : A.admissible Q H
  best : A.G₀ Q = A.score Q H
  optimal : ∀ Z : OptTrial A, A.energy Q M + A.penalty Q ≤ A.energy Z.Q Z.M + A.penalty Z.Q

namespace OptResult
variable {A : OptProblem I V} (Z : OptResult A)

def G₀ : ℝ := A.G₀ Z.Q
def D₀ : ℝ := A.D₀ Z.Q
def R : ℝ := A.residual Z.Q
def E : ℝ := A.energy Z.Q Z.M
def tau : ℝ := - Real.log (A.norm Z.H)
def W : Prob (I → V) where
  w x := A.prior.w x * mulF Z.H A.scopes x / A.norm Z.H
  nn x := div_nonneg (mul_nonneg (A.prior.nn _) (prod_nonneg fun i hi => (Z.adm.1 i hi).2 x |>.1))
    Z.adm.2.1.le
  total := by
    rw [← sum_div]
    exact div_self Z.adm.2.1.ne'

def ν (i : I) : Prob V where
  w a := (1-A.γ) * (Z.Q.marg i).w a + A.γ * (A.π i).w a
  nn a := add_nonneg (mul_nonneg (by linarith [Z.good.refresh_rate.2]) ((Z.Q.marg i).nn a))
    (mul_nonneg Z.good.refresh_rate.1.le ((A.π i).nn a))
  total := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Prob.total, Prob.total]
    ring

def refreshAt (x : I → V) (i : I) : Prob V where
  w a := (1-A.γ) * (if x i = a then 1 else 0) + A.γ * (A.π i).w a
  nn a := add_nonneg (mul_nonneg (by linarith [Z.good.refresh_rate.2]) (by split <;> norm_num))
    (mul_nonneg Z.good.refresh_rate.1.le ((A.π i).nn a))
  total := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Prob.total]
    simp

def Qtilde : Prob (I → V) where
  w y := ∑ x, Z.Q.w x * (Prob.pi (Z.refreshAt x)).w y
  nn _ := sum_nonneg fun x _ => mul_nonneg (Z.Q.nn _) ((Prob.pi (Z.refreshAt x)).nn _)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, Prob.total, mul_one]

def K (e : Finset I) (x : I → V) : ℝ :=
  if e ∈ A.edges then kernel Z.Qtilde e x else 1
def Γ (S : Finset I) (x : I → V) : ℝ :=
  (∏ i ∈ S, (Z.ν i).w (x i)) * kg Z.K S x
def F (D : ℝ) (f : Finset I) (x : I → V) : ℝ :=
  if f ∈ A.faces then min (Z.Q.within f x / Z.Γ f x) (Real.exp (4*D+40)) else 1
def Mdagger (e : Finset I) : (I → V) → ℝ := rebase A.π Z.ν e (A.c e) A.b (Z.M e)
def d (e : Finset I) (x : I → V) : ℝ :=
  A.β * Real.log (Z.K e x) - A.c e * Real.log (Z.Mdagger e x)
def cond (y : I) (x : I → V) (a : V) : ℝ :=
  Z.Q.within (insert y A.old) (Function.update x y a) / Z.Q.within A.old x

end OptResult
end R3

end

/-!
Numerical choices for the scale separation in Section 13 of the
manuscript submitted by Ryan Alweiss, Hexagon 2612.02598v2.
The layer k is indexed by the clique size 2^k. Costs that need
to be shared across layers do not depend on k.
-/

noncomputable section
open scoped Classical
open Finset Filter

namespace R3.Params

def t (p : ℕ) : ℕ := scN p 3
def ins (p k : ℕ) : ℝ := sc p 4 * dCost p k
def clearCost (p k : ℕ) : ℝ := (sc p 4)^2 * dCost p k
def prom (p k : ℕ) : ℝ := (sc p 4)^3 * dCost p k
def energy (p k : ℕ) : ℝ := (sc p 4)^10 * dCost p k
def faceCap (p k : ℕ) : ℝ := 4 * energy p k + 40
def score (p k : ℕ) : ℝ := (sc p 4)^20 * dCost p k
def extend (p k : ℕ) : ℝ := dCost p k * sc p 5 / 4
def epsDrop (p : ℕ) : ℝ := (sc p 150)⁻¹
def sigma (p : ℕ) : ℝ := 1 / (4 * sc p 150)
def nloc (p : ℕ) : ℕ := scN p 220
def stepCost (p : ℕ) : ℝ := sc p 230
def mixedCap (p : ℕ) : ℝ := sc p 240

def delta (p : ℕ) : ℝ := (sc p 40)⁻¹
def middle (p : ℕ) : ℝ := sc p 60
def beta (p : ℕ) : ℝ := (sc p 80)⁻¹
def postTol (p : ℕ) : ℝ := (sc p 100)⁻¹
def omegaPrice (p : ℕ) : ℝ := (sc p 120)⁻¹
def decrease (p : ℕ) : ℝ := (sc p 140)⁻¹
def epsOne (p : ℕ) : ℝ := (sc p 160)⁻¹
def preTol (p : ℕ) : ℝ := (sc p 180)⁻¹
def gap (p : ℕ) : ℝ := (sc p 260)⁻¹
def oldCap (p : ℕ) : ℝ := sc p 280
def cap (p : ℕ) : ℝ := sc p 400
def errorExp (p : ℕ) : ℝ := sc p 450
def sharp (p : ℕ) : ℝ := sc p 710
def eta (p : ℕ) : ℝ := Real.exp (-(sc p 740))
def refresh (p : ℕ) : ℝ := (eta p)^3

def vbase (p : ℕ) : ℝ := sc p 800
def alphaZero (p : ℕ) : ℝ := 1 / (vbase p)^10
def alphaPre (p : ℕ) : ℝ := 1 / (vbase p)^14
def alphaMid (p : ℕ) : ℝ := 1 / (vbase p)^22
def alphaOne (p k : ℕ) : ℝ := 1 / (rCost p k * (vbase p)^30)
def alphaTwo (p k : ℕ) : ℝ := 1 / (rCost p k * (vbase p)^50)
def alphaPacket (p : ℕ) : ℝ := 10 * (t p:ℝ) / (vbase p)^10
def shiftMid (p : ℕ) : ℝ := (vbase p)^18
def shiftPost (p k : ℕ) : ℝ := rCost p k * (vbase p)^26
def shiftPre (p k : ℕ) : ℝ := rCost p k * (vbase p)^38
def lawCost (p k : ℕ) : ℝ := rCost p k * sc p 900 / 4

def carryPre (p : ℕ) : ℝ := (vbase p)^16
def carryMid (p : ℕ) : ℝ := (vbase p)^24
def carryOne (p k : ℕ) : ℝ := rCost p k * (vbase p)^32
def carryTwo (p k : ℕ) : ℝ := rCost p k * (vbase p)^52
def unitShift (p k : ℕ) : ℝ := 2 * shiftPre p k + 3 * carryTwo p k
def hotShift (p k j : ℕ) : ℝ :=
  rCost p k + 1 + ((j:ℝ) + 3) * (shiftMid p + carryMid p)
def allShift (p k j : ℕ) : ℝ := ((j:ℝ) + 1) * unitShift p k

inductive Kind where
  | fresh
  | first
  | joint
  deriving DecidableEq

def oldShift (p k : ℕ) (kind : Kind) (j : ℕ) : ℝ :=
  match kind with
  | .fresh => rCost p k + 1 + ((j:ℝ)+3) * carryPre p
  | .first => 1 + ((j:ℝ)+3) * carryPre p
  | .joint => rCost p k + 2 + ((j:ℝ)+3) * carryOne p k

lemma sc_pos (p j : ℕ) : 0 < sc p j := by
  unfold sc scN
  positivity

lemma sc_one (p j : ℕ) : 1 ≤ sc p j := by
  unfold sc scN
  exact_mod_cast (Nat.one_le_two_pow : 1 ≤ (2:ℕ)^(p^j))

lemma d_one (p k : ℕ) : 1 ≤ dCost p k := one_le_pow₀ (sc_one p 5)
lemma r_one (p k : ℕ) : 1 ≤ rCost p k := one_le_pow₀ (sc_one p 900)
lemma d_pos (p k : ℕ) : 0 < dCost p k := zero_lt_one.trans_le (d_one p k)
lemma r_pos (p k : ℕ) : 0 < rCost p k := zero_lt_one.trans_le (r_one p k)
lemma t_cast (p : ℕ) : (t p:ℝ) = sc p 3 := rfl
lemma nloc_cast (p : ℕ) : (nloc p:ℝ) = sc p 220 := rfl

end R3.Params

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3

def splice {I V : Type} [DecidableEq I] (S : Finset I) (x y : I → V) : I → V :=
  fun i => if i ∈ S then x i else y i

namespace Prob
variable {α β : Type} [Fintype α] [Fintype β] (P : Prob α)
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

theorem avg_const (c : ℝ) : P.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul,P.total,one_mul]

theorem avg_zero : P.avg (fun _ => 0) = 0 := P.avg_const 0

theorem avg_one : P.avg (fun _ => 1) = 1 := P.avg_const 1

theorem avg_add (f g : α → ℝ) :
    P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_sub (f g : α → ℝ) :
    P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (f : α → ℝ) (c : ℝ) :
    P.avg (fun x => f x * c) = P.avg f * c := by
  simp only [avg, ← mul_assoc, sum_mul]

theorem avg_const_mul (c : ℝ) (f : α → ℝ) :
    P.avg (fun x => c * f x) = c * P.avg f := by
  simp only [avg,mul_sum,mul_left_comm c]

theorem avg_mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : P.avg f ≤ P.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nn x)

theorem avg_mono_w {f g : α → ℝ} (h : ∀ x, 0 < P.w x → f x ≤ g x) :
    P.avg f ≤ P.avg g := by
  apply sum_le_sum
  intro x _
  rcases (P.nn x).eq_or_lt with hx|hx
  · rw [← hx,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h x hx) hx.le

theorem avg_nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.avg f :=
  sum_nonneg fun x _ => mul_nonneg (P.nn x) (h x)

theorem avg_le {f : α → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : P.avg f ≤ c :=
  (P.avg_mono (g:=fun _ => c) h).trans_eq (P.avg_const c)

theorem le_avg {f : α → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ P.avg f :=
  (P.avg_const c).symm.le.trans (P.avg_mono h)

theorem avg_sum {J : Type} (S : Finset J) (f : J → α → ℝ) :
    P.avg (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, P.avg (f i) := by
  simp only [avg,mul_sum];rw [sum_comm]

theorem avg_comm (Q : Prob β) (f : α → β → ℝ) :
    P.avg (fun x => Q.avg (f x)) = Q.avg (fun y => P.avg (fun x => f x y)) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem avg_prod (Q : Prob β) (f : α × β → ℝ) :
    (P.prod Q).avg f = P.avg (fun x => Q.avg (fun y => f (x,y))) := by
  simp only [avg,prod,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem avg_map (f : α → β) (g : β → ℝ) :
    (P.map f).avg g = P.avg (fun x => g (f x)) := by
  simp only [avg,map,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem mass_nonneg (A : α → Prop) : 0 ≤ P.mass A :=
  P.avg_nonneg fun x => by split <;> norm_num

theorem mass_le_one (A : α → Prop) : P.mass A ≤ 1 :=
  P.avg_le fun x => by split <;> norm_num

theorem mass_mono {A B : α → Prop} (h : ∀ x, A x → B x) : P.mass A ≤ P.mass B := by
  apply P.avg_mono
  intro x
  by_cases hA : A x
  · simp [hA,h x hA]
  · simp [hA]; split <;> norm_num

theorem w_le_one (x : α) : P.w x ≤ 1 :=
  (single_le_sum (f:=P.w) (fun y _ => P.nn y) (mem_univ x)).trans_eq P.total

theorem avg_pi_prod (π : I → Prob V) (S : Finset I) (u : I → V → ℝ) :
    (Prob.pi π).avg (fun x => ∏ i ∈ S, u i (x i)) = ∏ i ∈ S, (π i).avg (u i) := by
  let h (i : I) (v : V) := if i ∈ S then u i v else 1
  have h1 (x : I → V) : (∏ i ∈ S, u i (x i)) = ∏ i, h i (x i) := by
    simp [h]
  simp only [avg,pi,h1, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i v => (π i).w v * h i v)]
  have h2 (i : I) : (∑ v, (π i).w v * h i v) =
      if i ∈ S then ∑ v, (π i).w v * u i v else 1 := by
    by_cases hi : i ∈ S
    · simp only [h,hi,ite_true]
    · simp [h,hi,(π i).total]
  simp only [h2,← prod_filter,filter_mem_eq_inter,univ_inter]

theorem avg_pi_splice (π : I → Prob V) (S : Finset I) (f : (I → V) → ℝ) :
    (Prob.pi π).avg (fun x => (Prob.pi π).avg (fun y => f (splice S x y))) =
      (Prob.pi π).avg f := by
  let swap : (I → V) × (I → V) → (I → V) × (I → V) :=
    fun z => (splice S z.1 z.2, splice S z.2 z.1)
  have hi : Function.Involutive swap := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [swap,splice,h]
  let e := hi.toPerm
  let M := Prob.pi π
  have hh (z : (I → V) × (I → V)) : (M.prod M).w (e z) = (M.prod M).w z := by
    change (∏ i, (π i).w (splice S z.1 z.2 i)) * (∏ i, (π i).w (splice S z.2 z.1 i)) =
      (∏ i, (π i).w (z.1 i)) * (∏ i, (π i).w (z.2 i))
    rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [h,splice,mul_comm]
  calc
    _ = (M.prod M).avg (fun z => f (e z).1) := by rw [avg_prod];rfl
    _ = (M.prod M).avg (fun z => f z.1) := by
      simpa only [avg,hh] using (Equiv.sum_comp e (fun z => (M.prod M).w z * f z.1))
    _ = _ := by rw [avg_prod];simp only [avg_const];rfl

theorem mass_eq_sum (A : α → Prop) [DecidablePred A] :
    P.mass A = ∑ x ∈ univ.filter A, P.w x := by
  unfold mass avg
  simp only [mul_ite,mul_one,mul_zero, sum_filter]

theorem map_w (f : α → β) (b : β) : (P.map f).w b = P.mass (fun a => f a = b) := by
  simp only [map,mass,avg,mul_ite,mul_one,mul_zero]

theorem within_res (Q : Prob (I → V)) (S : Finset I) (x : I → V) :
    Q.within S x = (Q.res S).w (fun i => x i) := by
  rw [res,map_w]
  unfold within
  congr 1
  funext y
  apply propext
  exact ⟨fun h => funext fun i => h i.val i.property,fun h i hi => congrFun h ⟨i,hi⟩⟩

theorem avg_pi_apply (π : I → Prob V) (i : I) (f : V → ℝ) :
    (Prob.pi π).avg (fun x => f (x i)) = (π i).avg f := by
  simpa only [prod_singleton] using avg_pi_prod π {i} (fun _ => f)

theorem within_pi (π : I → Prob V) (S : Finset I) (x : I → V) :
    (Prob.pi π).within S x = ∏ i ∈ S, (π i).w (x i) := by
  let u (i : I) (v : V) : ℝ := if v = x i then 1 else 0
  have h (y : I → V) : (if ∀ i ∈ S, y i = x i then (1:ℝ) else 0) =
      ∏ i ∈ S, u i (y i) := by
    split
    next he => exact (prod_eq_one fun i hi => by simp [u,he i hi]).symm
    next he =>
      push Not at he
      obtain ⟨j,hj,hne⟩ := he
      exact (prod_eq_zero hj (by simp [u,hne])).symm
  unfold within mass
  refine Eq.trans (b:=∏ i ∈ S, (π i).avg (u i)) ?_ ?_
  · rw [← avg_pi_prod]
    congr 1
    funext y
    rw [← h y]
    congr 1
  apply prod_congr rfl
  intro i _
  simp [avg,u]

theorem within_ge (Q : Prob (I → V)) (S : Finset I) (x : I → V) : Q.w x ≤ Q.within S x := by
  rw [within,mass_eq_sum]
  exact single_le_sum (f:=Q.w) (fun j _ => Q.nn j) (mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩)

theorem within_pos (Q : Prob (I → V)) (S : Finset I) {x : I → V} (hx : 0 < Q.w x) :
    0 < Q.within S x := hx.trans_le (Q.within_ge S x)

theorem marg_ge (Q : Prob (I → V)) (i : I) (x : I → V) : Q.w x ≤ (Q.marg i).w (x i) := by
  rw [marg,map_w,mass_eq_sum]
  exact single_le_sum (f:=Q.w) (fun j _ => Q.nn j) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

end Prob
end R3

end

/-!
A static version of the local construction in Hexagon 2612.02598v2,
section 12. The argument needs only the immediate local records and the
compatibility of their exposed data. It permits arbitrary copying.
-/

noncomputable section
open scoped Classical
namespace R3.Station

section Elimination
variable {X R : Type*} (a : X → ℕ) (b : R → ℕ) (N : X → Set R)
  (C : R → Set R → Prop)

/-- Entering r from s works for every filling of the remaining ports of r. -/
private def responds (s r : R) : Prop :=
  ∀ Q, C r Q → ∃ y, a y < b r ∧ N y ⊆ insert s Q

private def safe (d : ℕ) (r : R) : Prop :=
  ∀ s, b r + b s < d → responds a b N C s r → ¬ safe (b r + b s) s
termination_by d
decreasing_by omega

private lemma safe_down {d e : ℕ} {r : R}
    (h : safe a b N C d r) (hle : e ≤ d) : safe a b N C e r := by
  rw [safe] at h ⊢
  exact fun s hs => h s (hs.trans_le hle)

private def valid (x : X) : Prop :=
  ∀ r ∈ N x, safe a b N C (a x + b r + 1) r

/-- A local alternative forces its terminal conclusion. The two nonterminal
possibilities are a paid local change and a traversal paying at the receiver. -/
theorem finish (G : Prop) (initial : ∃ x, N x = ∅)
    (step : ∀ x, G ∨
      (∃ y, a y < a x ∧ ∀ r ∈ N y, r ∈ N x ∨ (b r ≤ a x ∧ C r (N x))) ∨
      ∃ r ∈ N x, ∃ s, b s ≤ a x ∧ C s (N x) ∧
        ∀ Q, C r Q → ∃ y, a y < b r ∧ N y ⊆ insert s Q) : G := by
  have hex : ∃ k : ℕ, ∃ x, a x = k ∧ valid a b N C x := by
    obtain ⟨x,hx⟩ := initial
    exact ⟨a x,x,rfl,by simp [valid,hx]⟩
  obtain ⟨x,hk,hx⟩ := Nat.find_spec hex
  have no (y : X) (hy : a y < a x) (hv : valid a b N C y) : False :=
    Nat.find_min hex (hk ▸ hy : a y < Nat.find hex) ⟨y,rfl,hv⟩
  have ready (r : R) (hr : b r ≤ a x) (hC : C r (N x)) (d : ℕ) : safe a b N C d r := by
    rw [safe]
    intro s _ hback hs
    obtain ⟨y,hy,hN⟩ := hback (N x) hC
    apply no y (hy.trans_le hr)
    intro u hu
    rcases Set.mem_insert_iff.mp (hN hu) with rfl|hu'
    · exact safe_down a b N C hs (by omega)
    · exact safe_down a b N C (hx u hu') (by omega)
  rcases step x with hg|⟨y,hy,hN⟩|⟨r,hr,s,hs,hC,hback⟩
  · exact hg
  · exfalso
    apply no y hy
    intro u hu
    rcases hN u hu with h|⟨hu',hC⟩
    · exact safe_down a b N C (hx u h) (by omega)
    · exact ready u hu' hC _
  · have h := hx r hr
    rw [safe] at h
    exact (h s (by omega) hback (ready s hs hC _)).elim

end Elimination

/-- Energy charges including the conversion back to ordinary coefficients. -/
structure Clock where
  t : ℕ
  N : ℕ
  ci : ℝ
  cp : ℝ
  σ : ℝ
  ci_nn : 0 ≤ ci
  cp_nn : 0 ≤ cp
  pos : 0 < σ
  small : σ ≤ 1
  cap : 1 + (t:ℝ) * ((cp + (t:ℝ)*(ci+1) + 2) + (ci+1)) ≤ (N:ℝ)*σ

namespace Clock

def B (k : Clock) : ℝ := k.ci+1
def A (k : Clock) : ℝ := k.cp + (k.t:ℝ)*k.B+2
def budget (k : Clock) : ℝ := 1+(k.t:ℝ)*(k.A+k.B)
def credit (k : Clock) (j : ℕ) : ℕ := k.N-j

/-- j is the local age, r counts roles and s counts certificates. -/
def Paid (k : Clock) (j r s : ℕ) (E : ℝ) : Prop :=
  E + (j:ℝ)*k.σ ≤ (r:ℝ)*k.A + (s:ℝ)*k.B

lemma B_one (k : Clock) : 1 ≤ k.B := by unfold B; linarith [k.ci_nn]
lemma B_nn (k : Clock) : 0 ≤ k.B := zero_le_one.trans k.B_one
lemma A_nn (k : Clock) : 0 ≤ k.A :=
  (add_nonneg (add_nonneg k.cp_nn (mul_nonneg (by positivity) k.B_nn)) (by norm_num))
lemma budget_le (k : Clock) : k.budget ≤ (k.N:ℝ)*k.σ := k.cap

lemma initial (k : Clock) : k.Paid 0 0 0 0 := by simp [Paid]

variable {k : Clock} {j i r s s' : ℕ} {E E' : ℝ}

lemma Paid.bound (h : k.Paid j r s E) (hr : r ≤ k.t) (hs : s ≤ k.t) :
    E + 1 + (j:ℝ)*k.σ ≤ k.budget := by
  unfold Paid at h
  unfold budget
  have ha := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hr) k.A_nn
  have hb := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hs) k.B_nn
  linarith

lemma Paid.age (h : k.Paid j r s E) (hr : r ≤ k.t) (hs : s ≤ k.t) (hE : -1 ≤ E) :
    j ≤ k.N := by
  have h₁ : (j:ℝ)*k.σ ≤ k.N*k.σ := by linarith [h.bound hr hs, k.budget_le]
  exact_mod_cast (mul_le_mul_iff_left₀ k.pos).mp h₁

lemma credit_anti (k : Clock) (h : j ≤ i) : k.credit i ≤ k.credit j := by
  unfold credit
  omega

lemma credit_drop (k : Clock) (h : j+1 ≤ k.N) : k.credit (j+1) < k.credit j := by
  unfold credit
  omega

lemma Paid.drop (h : k.Paid j r s E) (he : E' ≤ E-k.σ) : k.Paid (j+1) r s E' := by
  unfold Paid at *
  rw [Nat.cast_add, Nat.cast_one]
  linarith

lemma Paid.clear (h : k.Paid j r s E) (hs : s ≤ s'+3) (he : E' ≤ E-4*k.B) :
    k.Paid (j+1) r s' E' := by
  have hc : (s:ℝ) ≤ (s':ℝ)+3 := by exact_mod_cast hs
  have hm := mul_le_mul_of_nonneg_right hc k.B_nn
  unfold Paid at *
  rw [Nat.cast_add, Nat.cast_one]
  linarith [k.small,k.B_one]

lemma Paid.cert (h : k.Paid j r s E) (he : E' ≤ E+k.ci) :
    k.Paid (j+1) r (s+1) E' := by
  unfold Paid B at *
  push_cast
  linarith [k.small]

lemma Paid.birth (h : k.Paid j r s E) (hs : s ≤ k.t) :
    k.Paid (j+1) (r+1) 0 (E+k.cp+k.σ) := by
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hs) k.B_nn
  unfold Paid at *
  push_cast
  have ha : k.A = k.cp + (k.t:ℝ)*k.B+2 := rfl
  linarith [k.small]

lemma Paid.promote (h : k.Paid j r s E) (hs : s ≤ k.t) (he : E' ≤ E+k.cp) :
    k.Paid (j+1) (r+1) 0 E' := by
  have hb := h.birth hs
  unfold Paid at hb ⊢
  linarith [k.pos]

lemma Paid.arrive (h : k.Paid j r s (E+k.cp+k.σ)) (he : E' ≤ E+k.cp) :
    k.Paid (j+1) r s E' := h.drop (by linarith)

variable {ι : Type*} [DecidableEq ι] {S T : Finset ι} {x : ι}

lemma Paid.clear_set (h : k.Paid j S.card T.card E) (U : Finset ι) (hu : U.card ≤ 3)
    (he : E' ≤ E-4*k.B) : k.Paid (j+1) S.card (T \ U).card E' := by
  exact h.clear ((Finset.card_le_card_sdiff_add_card (s:=T) (t:=U)).trans
    (Nat.add_le_add_left hu _)) he

lemma Paid.cert_set (h : k.Paid j S.card T.card E) (hx : x ∉ T)
    (he : E' ≤ E+k.ci) : k.Paid (j+1) S.card (insert x T).card E' := by
  rw [Finset.card_insert_of_notMem hx]
  exact h.cert he

lemma Paid.promote_set (h : k.Paid j S.card T.card E) (hx : x ∉ S)
    (ht : T.card ≤ k.t) (he : E' ≤ E+k.cp) : k.Paid (j+1) (insert x S).card 0 E' := by
  rw [Finset.card_insert_of_notMem hx]
  exact h.promote ht he

lemma Paid.birth_set (h : k.Paid j S.card T.card E) (hx : x ∉ S)
    (ht : T.card ≤ k.t) : k.Paid (j+1) (insert x S).card 0 (E+k.cp+k.σ) := by
  rw [Finset.card_insert_of_notMem hx]
  exact h.birth ht

end Clock
end R3.Station

end

/-!
Single-future scores and the joint cost of a change of priors.
See the manuscript submitted by Ryan Alweiss, Hexagon 2612.02598v2, §7.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

/-- A stored gate is read in future, old order. -/
structure Sender (Q : Prob (I → V)) (F : Finset I) where
  sel : I
  sel_mem : sel ∈ F
  gate : I → V → V → Prop
  closed : ∀ i ∉ F, ∀ x : I → V, gate i (x sel) (x i) → 0 < Q.within {sel,i} x

def Sender.failure {Q : Prob (I → V)} {F : Finset I} (S : Sender Q F)
    (i : I) : ℝ :=
  Q.mass fun x => ¬ S.gate i (x S.sel) (x i)

def Sender.loss {Q : Prob (I → V)} {F : Finset I} (S : Sender Q F)
    (A : Finset I) : ℝ :=
  Q.mass fun x => ∃ i ∈ A, ¬ S.gate i (x S.sel) (x i)

def Sender.acceptable {Q : Prob (I → V)} {F : Finset I} (S : Sender Q F)
    (A : Finset I) (χ : ℝ) : Prop :=
  (∀ i ∈ A, S.failure i ≤ 1/200) ∧ S.loss A ≤ χ/10

def score (m : ℕ) (g : ℝ) (r₀ r₁ old : (I → V) → ℝ) (x : I → V) : ℝ :=
  r₀ x + (m-1:ℝ) * r₁ x + g * old x

def sep (Q : Prob (I → V)) (i j : I) : Prob (V × V) :=
  Q.map (fun x => (x i,x j))

def discrepancy {α : Type} [Fintype α] (P Q : Prob α) : ℝ :=
  ∑ a, |P.w a - Q.w a|

/-- Inputs to the final weighted averaging argument. The two losses are
the residuals with respectively no old tuple and a fixed old tuple. -/
structure Ledger (B Ω : Type) [Fintype B] [Fintype Ω] where
  wt : Ω → ℝ
  wt_pos : ∀ w, 0 < wt w
  mul : B → ℕ
  mul_pos : ∀ i, 1 ≤ mul i
  cost : B → Ω → ℝ
  r₀ : B → Ω → ℝ
  r₁ : B → Ω → ℝ
  old : B → Ω → ℝ
  in₀ : B → ℝ
  in₁ : B → ℝ
  oldIn : B → ℝ

variable {B Ω : Type} [Fintype B] [Fintype Ω]

def Ledger.orig (L : Ledger B Ω) (g : ℝ) (i : B) : ℝ :=
  L.in₀ i + (L.mul i - 1:ℝ) * L.in₁ i + g * L.oldIn i

def Ledger.valid (L : Ledger B Ω) (t D g χ ζ C : ℝ) : Prop :=
  (Fintype.card B : ℝ) ≤ t ∧ (∀ i, (L.mul i : ℝ) ≤ t) ∧
  1 - 4*χ ≤ ∑ w, L.wt w ∧ (∑ w, L.wt w) ≤ 1 ∧
  (∀ i, L.orig g i ≤ D+1) ∧
  (∀ i, ∑ w, L.wt w * L.r₀ i w ≤ L.in₀ i + 6*Real.sqrt χ + 4*χ + 3*ζ) ∧
  (∀ i, ∑ w, L.wt w * L.r₁ i w ≤ L.in₁ i + 6*Real.sqrt χ + 4*χ + 3*ζ) ∧
  (∀ i, ∑ w, L.wt w * L.old i w ≤ L.oldIn i) ∧
  ∀ w, ∑ i, L.cost i w ≤
    (∑ i, (L.r₀ i w + (L.mul i - 1:ℝ) * L.r₁ i w + g * L.old i w)) +
      g * C + 4 * t^3 * ζ

end R3.Transfer

end

noncomputable section
open scoped Classical
open Finset Filter
namespace R3
namespace Fitting

def scopes {I : Type} [Fintype I] [DecidableEq I] (O : Finset I)
    (E : Finset (Finset I)) : Finset (Finset I) :=
  E ∪ ((univ \ O).image fun i => ({i} : Finset I)) ∪ (if O = ∅ then ∅ else {O})

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def base (Q : Prob (I → V)) (O : Finset I) (x : I → V) : ℝ :=
  Q.within O x * ∏ i ∈ univ \ O, (Q.marg i).w (x i)

def graph (Q : Prob (I → V)) (O : Finset I) (E : Finset (Finset I)) (x : I → V) : ℝ :=
  base Q O x * mulF (kernel Q) E x

def Fitted (Q A : Prob (I → V)) (O : Finset I) (E : Finset (Finset I)) (ε τ : ℝ) : Prop :=
  (∀ S ∈ scopes O E, tv A Q S ≤ τ) ∧
  ∃ (v : Fac I V) (b : Finset I → ℝ),
    (∀ S ∈ scopes O E, Depends S (v S) ∧ 0 ≤ b S ∧ ∀ x, |v S x| ≤ b S) ∧
    (∑ S ∈ scopes O E, b S) ≤ ε ∧
    ∀ x, A.w x = graph Q O E x * Real.exp (∑ S ∈ scopes O E, v S x)

end Fitting
end R3

end

/-!
Separation estimates for the numerical scales. Increasing a scale
index once absorbs any fixed power when the parameter p grows.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Params

variable {p k i j C : ℕ}

lemma sc_eq (p j : ℕ) : sc p j = (2:ℝ)^(p^j) := by
  simp [sc, scN]

lemma scN_pos (p j : ℕ) : 0 < scN p j := by unfold scN; positivity

lemma sc_mono (hp : 1 ≤ p) (h : i ≤ j) : sc p i ≤ sc p j := by
  rw [sc_eq, sc_eq]
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right hp h)

lemma scN_mono (hp : 1 ≤ p) (h : i ≤ j) : scN p i ≤ scN p j := by
  exact_mod_cast (show (scN p i : ℝ) ≤ scN p j from sc_mono hp h)

lemma sc_two (hp : 1 ≤ p) (j : ℕ) : 2 ≤ sc p j := by
  simpa [sc_eq] using sc_mono hp (Nat.zero_le j)

lemma sc_pow_le (hp : 1 ≤ p) (h : i < j) (hc : C ≤ p) :
    sc p i ^ C ≤ sc p j := by
  rw [sc_eq, sc_eq, ← pow_mul]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  exact (Nat.mul_le_mul_left _ hc).trans ((Nat.pow_succ p i).symm.le.trans
    (Nat.pow_le_pow_right hp h))

lemma scN_pow_le (hp : 1 ≤ p) (h : i < j) (hc : C ≤ p) :
    scN p i ^ C ≤ scN p j := by
  exact_mod_cast (show (scN p i : ℝ) ^ C ≤ scN p j from sc_pow_le hp h hc)

lemma le_sc (hp : 1 ≤ p) (hi : 1 ≤ i) : (p:ℝ) ≤ sc p i := by
  apply le_trans _ (sc_mono hp hi)
  rw [sc_eq, pow_one]
  exact_mod_cast (Nat.lt_two_pow_self (n:=p)).le

lemma sc_log (p j : ℕ) : Real.log (sc p j) = (p:ℝ)^j * Real.log 2 := by
  rw [sc_eq, Real.log_pow, Nat.cast_pow]

lemma sc_log_le (p j : ℕ) : Real.log (sc p j) ≤ (p:ℝ)^j := by
  rw [sc_log]
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

lemma sc_absorb (h : i < j) (M : ℝ) (r : ℕ) :
    ∀ᶠ p : ℕ in atTop, M * sc p i ^ r ≤ sc p j := by
  obtain ⟨m,hm⟩ := exists_nat_gt M
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (m+r)] with p hp hpr
  have hM : M ≤ (sc p i)^m := by
    refine hm.le.trans (le_trans ?_ (pow_le_pow_left₀ (by norm_num) (sc_two hp i) m))
    exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
  calc
    _ ≤ (sc p i)^m * sc p i ^ r := mul_le_mul_of_nonneg_right hM (pow_nonneg (sc_pos p i).le _)
    _ = (sc p i)^(m+r) := (pow_add _ _ _).symm
    _ ≤ _ := sc_pow_le hp h hpr

lemma sc_absorb_one (h : i < j) (M : ℝ) :
    ∀ᶠ p : ℕ in atTop, M * sc p i ≤ sc p j := by
  simpa only [pow_one] using sc_absorb h M 1

lemma sc_absorb_layer (h : i+1 < j) (M : ℝ) (r : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ k ≤ p, M * sc p i ^ (k*r) ≤ sc p j := by
  filter_upwards [eventually_ge_atTop 1, sc_absorb h (max M 0) r] with p hp hm k hk
  rw [pow_mul]
  apply le_trans _ hm
  exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (pow_nonneg (sc_pos p i).le _)
    (sc_pow_le hp (Nat.lt_succ_self i) hk) _) (pow_nonneg (pow_nonneg (sc_pos p i).le _) _) (le_max_right _ _)

lemma sc_large (hi : 1 ≤ i) (M : ℝ) :
    ∀ᶠ p : ℕ in atTop, M ≤ sc p i := by
  simpa only [pow_zero, mul_one] using sc_absorb (i:=0) (j:=i) hi M 0

lemma d_mono (p : ℕ) (h : i ≤ j) : dCost p i ≤ dCost p j :=
  pow_le_pow_right₀ (sc_one p 5) h

lemma r_mono (p : ℕ) (h : i ≤ j) : rCost p i ≤ rCost p j :=
  pow_le_pow_right₀ (sc_one p 900) h

lemma d_step (p k : ℕ) : dCost p (k+1) = dCost p k * sc p 5 := pow_succ _ _

lemma r_step (p k : ℕ) : rCost p (k+1) = rCost p k * sc p 900 := pow_succ _ _

lemma d_upper (hp : 1 ≤ p) (hk : k ≤ p) : dCost p k ≤ sc p 6 :=
  sc_pow_le hp (by decide : 5 < 6) hk

lemma r_upper (hp : 1 ≤ p) (hk : k ≤ p) : rCost p k ≤ sc p 901 :=
  sc_pow_le hp (by decide : 900 < 901) hk

lemma n_eq (p : ℕ) : (2:ℝ) ^ p = sc p 1 := by rw [sc_eq, pow_one]

lemma q_upper (hp : 1 ≤ p) (hq : k ≤ (2^p)^p) : (k:ℝ) ≤ sc p 2 := by
  apply le_trans _ (sc_pow_le hp (by decide : 1 < 2) (le_refl p))
  rw [← n_eq]
  exact_mod_cast hq

end R3.Params

end

/-! Relabelling independent positions in the products of Hexagon 2612.02598v2,
section 2. The label map is injective only on the positions in use. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3

section
variable {I J V : Type} [DecidableEq I] [Nonempty V]
  {σ : J → I} {A S : Finset J} {K F : Fac I V}

def fillFrom (σ : J → I) (A : Finset J) (x : J → V) (i : I) : V :=
  if h : ∃ j ∈ A, σ j = i then x (Classical.choose h) else Classical.arbitrary V

def relabelFac (σ : J → I) (K : Fac I V) : Fac J V :=
  fun A x => K (A.image σ) (fillFrom σ A x)

end

variable {I J V : Type} {σ : J → I} {A S : Finset J} {K F : Fac I V}
  {h : (J → V) → ℝ} {lam H B L : ℝ}

section Projection
variable [DecidableEq I] [Nonempty V]

theorem fillFrom_apply (hi : Set.InjOn σ A) (x : J → V) {j : J} (hj : j ∈ A) :
    fillFrom σ A x (σ j) = x j := by
  have hp : ∃ k ∈ A, σ k = σ j := ⟨j,hj,rfl⟩
  have hs := Classical.choose_spec hp
  rw [fillFrom, dite_eq_left hp, hi hs.1 hj hs.2]

theorem relabel_eq (hK : Depends (A.image σ) (K (A.image σ))) (hi : Set.InjOn σ A)
    (x : J → V) (y : I → V) (h : ∀ j ∈ A, y (σ j) = x j) :
    relabelFac σ K A x = K (A.image σ) y := by
  apply hK
  intro i hi'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
  rw [fillFrom_apply hi x hj,h j hj]

theorem relabel_depends (σ : J → I) (K : Fac I V) (A : Finset J) :
    Depends A (relabelFac σ K A) := by
  intro x y he
  have h : fillFrom σ A x = fillFrom σ A y := by
    funext i
    unfold fillFrom
    split
    · rename_i hx
      exact he _ (Classical.choose_spec hx).1
    · rfl
  rw [relabelFac,h]
  rfl

theorem BoundedFac.relabel {E : Finset (Finset I)} (h : BoundedFac K E L)
    (σ : J → I) (T : Finset (Finset J)) (he : ∀ e ∈ T, e.image σ ∈ E) :
    BoundedFac (R3.relabelFac σ K) T L := by
  intro e hem
  exact ⟨relabel_depends _ _ _, fun x => (h _ (he _ hem)).2 (fillFrom σ e x)⟩

variable [DecidableEq J] [Fintype I] [Fintype J] [Fintype V] {ν : I → Prob V}

theorem avg_comp_injOn (ν : I → Prob V) (hi : Set.InjOn σ A) (hh : Depends A h) :
    (Prob.pi (ν ∘ σ)).avg h = (Prob.pi ν).avg (fun y => h (y ∘ σ)) := by
  let f (y : I → V) (j : A) := y (σ j)
  let ext (z : A → V) (j : J) := if hj : j ∈ A then z ⟨j,hj⟩ else Classical.arbitrary V
  have hv (z : A → V) (j : A) : ext z j = z j := by simp [ext,j.property]
  have he (z : A → V) :
      ((Prob.pi ν).map f).w z = ((Prob.pi (ν ∘ σ)).res A).w z := by
    let x := ext z
    let y := fillFrom σ A x
    have hxy (j : A) : y (σ j) = z j := (fillFrom_apply hi x j.property).trans (hv z j)
    have hf : (fun w => f w = z) = fun w => ∀ i ∈ A.image σ, w i = y i := by
      funext w
      apply propext
      constructor
      · intro hfw i hi'
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
        exact (congrFun hfw ⟨j,hj⟩).trans (hxy ⟨j,hj⟩).symm
      · intro hfw
        exact funext fun j => (hfw _ (mem_image_of_mem σ j.property)).trans (hxy j)
    have hz : (Prob.pi (ν ∘ σ)).within A x = ((Prob.pi (ν ∘ σ)).res A).w z := by
      rw [Prob.within_res, show (fun i : A => x i) = z from funext (hv z)]
    rw [Prob.map_w, hf, ← hz]
    change (Prob.pi ν).within (A.image σ) y = _
    rw [Prob.within_pi, Prob.within_pi, prod_image hi]
    exact prod_congr rfl fun j hj => by rw [show y (σ j) = x j from fillFrom_apply hi _ hj]; rfl
  let H (z : A → V) := h (ext z)
  have e (x : J → V) : H (fun j : A => x j) = h x :=
    hh _ _ (fun j hj => hv (fun a : A => x a) ⟨j,hj⟩)
  have eq : ((Prob.pi (ν ∘ σ)).res A).avg H = ((Prob.pi ν).map f).avg H := by
    simp only [Prob.avg,he]
  rw [Prob.res, Prob.avg_map, Prob.avg_map] at eq
  have ef (y : I → V) : H (f y) = h (y ∘ σ) := e (y ∘ σ)
  simpa only [e,ef] using eq

theorem avg_relabel (ν : I → Prob V) (hi : Set.InjOn σ A)
    (hK : Depends (A.image σ) (K (A.image σ))) :
    (Prob.pi (ν ∘ σ)).avg (relabelFac σ K A) = (Prob.pi ν).avg (K (A.image σ)) := by
  rw [avg_comp_injOn ν hi (relabel_depends _ _ _)]
  congr 1
  exact funext fun y => relabel_eq hK hi _ y (fun _ _ => rfl)

end Projection

variable [DecidableEq I] {E T : Finset (Finset J)}

theorem copy_pairs (hi : Set.InjOn σ A) :
    pairs (A.image σ) = (pairs A).image (Finset.image σ) := by
  ext e
  constructor
  · intro he
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp he
    have hp := Finset.mem_powerset.mpr hs
    rw [Finset.powerset_image] at hp
    obtain ⟨s,hsub,rfl⟩ := mem_image.mp hp
    have hsa := Finset.mem_powerset.mp hsub
    rw [card_image_of_injOn (hi.mono hsa)] at hc
    exact mem_image.mpr ⟨s, mem_powersetCard.mpr ⟨hsa,hc⟩, rfl⟩
  · intro he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    obtain ⟨hsa,hc⟩ := mem_powersetCard.mp hs
    exact mem_powersetCard.mpr ⟨image_mono σ hsa,(card_image_of_injOn (hi.mono hsa)).trans hc⟩

theorem SimpleScopes.image (h : SimpleScopes E T) (σ : J → I)
    (he : ∀ e ∈ E, Set.InjOn σ e) (ht : ∀ f ∈ T, Set.InjOn σ f) :
    SimpleScopes (E.image (Finset.image σ)) (T.image (Finset.image σ)) := by
  constructor
  · intro f hf
    obtain ⟨e,hm,rfl⟩ := mem_image.mp hf
    exact (card_image_of_injOn (he e hm)).trans (h.1 e hm)
  · intro f hf
    obtain ⟨e,hm,rfl⟩ := mem_image.mp hf
    exact ⟨(card_image_of_injOn (ht e hm)).trans (h.2 e hm).1, by
      rw [copy_pairs (ht e hm)]
      exact image_mono _ (h.2 e hm).2⟩

variable [Nonempty V]

lemma copy_mul_dep (K : Fac I V) (σ : J → I) (hE : ∀ e ∈ E, e ⊆ A) :
    Depends A (mulF (relabelFac σ K) E) := by
  intro x y hxy
  exact prod_congr rfl fun e he => relabel_depends σ K e x y
    (fun j hj => hxy j (hE e he hj))

lemma copy_kg_dep (K : Fac I V) (σ : J → I) (A : Finset J) :
    Depends A (kg (relabelFac σ K) A) :=
  copy_mul_dep K σ fun _ he => (mem_powersetCard.mp he).1

theorem copy_mul (hi : Set.InjOn σ S) (he : ∀ e ∈ E, e ⊆ S)
    (hK : ∀ e ∈ E, Depends (e.image σ) (K (e.image σ))) (y : I → V) :
    mulF (relabelFac σ K) E (y ∘ σ) = mulF K (E.image (Finset.image σ)) y := by
  have hm : Set.InjOn (Finset.image σ) E :=
    (Finset.image_injOn_powerset_of_injOn hi).mono
      (fun e he' => mem_powerset.mpr (he e he'))
  rw [mulF,mulF,prod_image hm]
  exact prod_congr rfl fun e h => relabel_eq (hK e h) (hi.mono (he e h)) _ y (fun _ _ => rfl)

theorem copy_kg (hi : Set.InjOn σ A) (hK : ∀ e ∈ pairs (A.image σ), Depends e (K e))
    (y : I → V) : kg (relabelFac σ K) A (y ∘ σ) = kg K (A.image σ) y := by
  rw [kg,kg,copy_pairs hi]
  apply copy_mul hi (fun e he => (mem_powersetCard.mp he).1) _ y
  intro e he
  apply hK
  rw [copy_pairs hi]
  exact mem_image_of_mem _ he

variable [DecidableEq J] [Fintype I] [Fintype J] [Fintype V] {ν : I → Prob V}

theorem avg_relabel_product (ν : I → Prob V) (hi : Set.InjOn σ S)
    (he : ∀ e ∈ E, e ⊆ S) (ht : ∀ f ∈ T, f ⊆ S)
    (hK : ∀ e ∈ E, Depends (e.image σ) (K (e.image σ)))
    (hF : ∀ f ∈ T, Depends (f.image σ) (F (f.image σ))) :
    (Prob.pi (ν ∘ σ)).avg (fun x => mulF (relabelFac σ K) E x * mulF (relabelFac σ F) T x) =
      (Prob.pi ν).avg (fun x => mulF K (E.image (Finset.image σ)) x *
        mulF F (T.image (Finset.image σ)) x) := by
  refine (avg_comp_injOn ν hi ?_).trans ?_
  · intro x y hxy
    exact congrArg₂ (· * ·) (copy_mul_dep K σ he x y hxy) (copy_mul_dep F σ ht x y hxy)
  · congr 1
    exact funext fun y => congrArg₂ (· * ·) (copy_mul hi he hK y) (copy_mul hi ht hF y)

theorem avg_relabel_face (ν : I → Prob V) (hi : Set.InjOn σ A)
    (hK : ∀ e ∈ pairs (A.image σ), Depends e (K e))
    (hF : Depends (A.image σ) (F (A.image σ))) :
    (Prob.pi (ν ∘ σ)).avg (fun x => kg (relabelFac σ K) A x * relabelFac σ F A x) =
      (Prob.pi ν).avg (fun x => kg K (A.image σ) x * F (A.image σ) x) := by
  refine (avg_comp_injOn ν hi ?_).trans ?_
  · intro x y hxy
    exact congrArg₂ (· * ·) (copy_kg_dep K σ A x y hxy) (relabel_depends σ F A x y hxy)
  · congr 1
    exact funext fun y => congrArg₂ (· * ·) (copy_kg hi hK y)
      (relabel_eq hF hi _ y fun _ _ => rfl)

omit [Fintype I] [Fintype J] [Fintype V] [DecidableEq J] [Nonempty V] in
private lemma lift_maskOne (hi : Set.InjOn σ A) (u : J → V → ℝ)
    (hu : ∀ j ∈ A, Mask (u j)) :
    (∀ i ∈ A.image σ, Mask (fillFrom σ A u i)) ∧
    ∀ y : I → V, maskOne A u (y ∘ σ) = maskOne (A.image σ) (fillFrom σ A u) y := by
  constructor
  · intro i hi'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
    rw [fillFrom_apply hi u hj]
    exact hu j hj
  · intro y
    rw [maskOne,maskOne,prod_image hi]
    exact prod_congr rfl fun j hj => by rw [fillFrom_apply hi u hj]; rfl

omit [Fintype I] [Fintype J] [DecidableEq J] [Nonempty V] in
private lemma lift_means (ν : I → Prob V) (hi : Set.InjOn σ A) (u : J → V → ℝ) :
    (∏ i ∈ A.image σ, (ν i).avg (fillFrom σ A u i)) =
      ∏ j ∈ A, ((ν ∘ σ) j).avg (u j) := by
  rw [prod_image hi]
  exact prod_congr rfl fun j hj => by rw [fillFrom_apply hi u hj]; rfl

omit [Fintype I] [Fintype J] [Fintype V] [DecidableEq I] [DecidableEq J] [Nonempty V] in
private lemma maskOne_dep (A : Finset J) (u : J → V → ℝ) :
    Depends A (maskOne A u) := by
  intro x y he
  exact prod_congr rfl fun j hj => congrArg (u j) (he j hj)

theorem KU.relabel (h : KU ν K (A.image σ) lam H) (hi : Set.InjOn σ A)
    (hK : Depends (A.image σ) (K (A.image σ))) :
    KU (ν ∘ σ) (R3.relabelFac σ K) A lam H := by
  intro u hu
  obtain ⟨hum,hum'⟩ := lift_maskOne hi u hu
  have ht := h _ hum
  rw [lift_means ν hi u] at ht
  refine le_trans (le_of_eq ?_) ht
  refine (avg_comp_injOn ν hi ?_).trans ?_
  · intro x y hxy
    exact congrArg₂ (· * ·) (relabel_depends σ K A x y hxy) (maskOne_dep A u x y hxy)
  · congr 1
    exact funext fun y => congrArg₂ (· * ·)
      (relabel_eq hK hi _ y (fun _ _ => rfl)) (hum' y)

omit [Fintype I] [Fintype J] [Fintype V] [DecidableEq J] [Nonempty V] in
private lemma lift_maskPair (hi : Set.InjOn σ A) (v : Fac J V)
    (hv : ∀ e ∈ pairs A, Depends e (v e) ∧ Mask (v e)) :
    ∃ w : Fac I V, (∀ e ∈ pairs (A.image σ), Depends e (w e) ∧ Mask (w e)) ∧
      ∀ y : I → V, kg v A (y ∘ σ) = kg w (A.image σ) y := by
  let e' (e : Finset I) := A.filter (fun j => σ j ∈ e)
  let w : Fac I V := fun e y => v (e' e) (y ∘ σ)
  have hw (s : Finset J) (hs : s ∈ pairs A) (y : I → V) :
      w (s.image σ) y = v s (y ∘ σ) := by
    have hsub : s ⊆ A := (mem_powersetCard.mp hs).1
    have he : e' (s.image σ) = s := by
      ext j
      unfold e'
      rw [mem_filter,mem_image]
      constructor
      · rintro ⟨hj,k,hk,hkj⟩
        exact hi (hsub hk) hj hkj ▸ hk
      · intro hj
        exact ⟨hsub hj,j,hj,rfl⟩
    unfold w
    rw [he]
  refine ⟨w,?_,?_⟩
  · rw [copy_pairs hi]
    intro e he
    obtain ⟨s,hs,rfl⟩ := mem_image.mp he
    constructor
    · intro x y hxy
      rw [hw s hs,hw s hs]
      exact (hv _ hs).1 _ _ fun j hj => hxy _ (mem_image_of_mem σ hj)
    · intro y
      rw [hw s hs]
      exact (hv _ hs).2 _
  · intro y
    have hinj : Set.InjOn (Finset.image σ) (pairs A) :=
      (Finset.image_injOn_powerset_of_injOn hi).mono
        (fun _ he => mem_powerset.mpr (mem_powersetCard.mp he).1)
    rw [kg,kg,mulF,mulF,copy_pairs hi,prod_image hinj]
    exact prod_congr rfl fun s hs => (hw s hs y).symm

theorem FU.relabel (h : FU ν K F (A.image σ) lam B H) (hi : Set.InjOn σ A)
    (hK : ∀ e ∈ pairs (A.image σ), Depends e (K e))
    (hF : Depends (A.image σ) (F (A.image σ))) :
    FU (ν ∘ σ) (R3.relabelFac σ K) (R3.relabelFac σ F) A lam B H := by
  intro u v hu hv
  obtain ⟨hum,hum'⟩ := lift_maskOne hi u hu
  obtain ⟨w,hwm,hwm'⟩ := lift_maskPair hi v hv
  have hvd : Depends A (kg v A) := by
    intro x y he
    exact prod_congr rfl fun e he' => (hv e he').1 x y
      (fun j hj => he j ((mem_powersetCard.mp he').1 hj))
  have hl : Depends A (fun x => kg (relabelFac σ K) A x * relabelFac σ F A x *
      maskOne A u x * kg v A x) := by
    intro x y he
    dsimp only
    rw [copy_kg_dep K σ A x y he, relabel_depends σ F A x y he, maskOne_dep A u x y he, hvd x y he]
  have hr : Depends A (fun x => kg (relabelFac σ K) A x * maskOne A u x * kg v A x) := by
    intro x y he
    dsimp only
    rw [copy_kg_dep K σ A x y he, maskOne_dep A u x y he, hvd x y he]
  have hf (y : I → V) : relabelFac σ F A (y ∘ σ) = F (A.image σ) y :=
    relabel_eq hF hi _ y fun _ _ => rfl
  rw [avg_comp_injOn ν hi hl, avg_comp_injOn ν hi hr, ← lift_means ν hi]
  simp_rw [copy_kg hi hK, hf, hum', hwm']
  exact h _ _ hum hwm


end R3

end

noncomputable section
open scoped Classical
open Finset Filter Real
namespace R3

private lemma pin_aux {u : ℝ} (hu : 0 < u) :
    3*(u-1)^2/(2*(1+2*u)) ≤ (u-1)-log u := by
  let f (x : ℝ) := (x-1)-log x-3*(x-1)^2/(2*(1+2*x))
  let g (x : ℝ) := (x-1)^3/(x*(1+2*x)^2)
  have h (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    have hy : 0 < (1+2*x) := by positivity
    have h1 := (hasDerivAt_id' x).sub_const 1
    have h2 := (h1.pow 2).const_mul (3:ℝ)
    have h3 := (((hasDerivAt_id' x).const_mul 2).const_add 1).const_mul 2
    have h4 := (h1.sub (Real.hasDerivAt_log hx.ne')).sub
      (h2.div h3 (by change (2:ℝ)*(1+2*x) ≠ 0;positivity))
    unfold f
    convert h4 using 1
    unfold g
    simp only [Pi.pow_apply]
    field_simp
    ring
  suffices f 1 ≤ f u by
    have h1 : f 1 = 0 := by simp [f]
    rw [h1] at this
    exact sub_nonneg.mp this
  rcases le_total u 1 with hlu | hlu
  · have ha : AntitoneOn f (Set.Icc u 1) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=g) (convex_Icc u 1)
      · exact fun x hx => (h x (hu.trans_le hx.1)).continuousAt.continuousWithinAt
      · exact fun x hx => (h x (hu.trans_le (interior_subset hx).1)).hasDerivWithinAt
      · intro x hx
        have hb := interior_subset hx
        have hp : 0 < x := hu.trans_le hb.1
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity : 0 ≤ x*(1+2*x)^2)
        have hm : x-1 ≤ 0 := sub_nonpos.mpr hb.2
        rw [show (3:ℕ)=2+1 from rfl,pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hm
    exact ha ⟨le_rfl,hlu⟩ ⟨hlu,le_rfl⟩ hlu
  · have ha : MonotoneOn f (Set.Icc 1 u) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=g) (convex_Icc 1 u)
      · exact fun x hx => (h x (zero_lt_one.trans_le hx.1)).continuousAt.continuousWithinAt
      · exact fun x hx => (h x (zero_lt_one.trans_le (interior_subset hx).1)).hasDerivWithinAt
      · intro x hx
        have hp : 1 ≤ x := (interior_subset hx).1
        have hs : 0 ≤ x-1 := sub_nonneg.mpr hp
        unfold g
        positivity
    exact ha ⟨le_rfl,hlu⟩ ⟨hlu,le_rfl⟩ hlu

private lemma pin_point {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : b = 0 → a = 0) :
    let c := a*log (a/b)+b-a
    0 ≤ c ∧ |a-b|^2 ≤ ((a+2*b)/3) * (2*c) := by
  dsimp only
  rcases ha.eq_or_lt with h|h
  · subst a
    simp only [zero_mul,zero_add,sub_zero,zero_sub,abs_neg,sq_abs]
    exact ⟨hb,by nlinarith only [sq_nonneg b]⟩
  have h' : 0 < b := hb.lt_of_ne fun k => h.ne (hac k.symm).symm
  have hc := pin_aux (div_pos h' h)
  rw [Real.log_div h'.ne' h.ne'] at hc
  have hn : 0 ≤ b/a-1-(log b-log a) := le_trans (by positivity) hc
  rw [Real.log_div h.ne' h'.ne']
  constructor
  · have he := mul_nonneg h.le hn
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ h.ne'] at he
    linarith
  · rw [sq_abs]
    have hp : 0 < a+2*b := by positivity
    field_simp at hc
    linarith only [hc]

variable {α β : Type} [Fintype α] [Fintype β] {P Q : Prob α}

theorem KL_nonneg (h : P.ac Q) : 0 ≤ KL P Q := by
  have hh := sum_nonneg (s:=univ) (fun x _ => (pin_point (P.nn x) (Q.nn x) (h x)).1)
  rw [sum_sub_distrib,sum_add_distrib,Q.total,P.total] at hh
  exact (by simpa only [add_sub_cancel_right] using hh :
    0 ≤ ∑ x, P.w x * log (P.w x/Q.w x))

theorem pinsker (h : P.ac Q) : (∑ x, |P.w x - Q.w x|)^2 ≤ 2 * KL P Q := by
  have hp (x) := pin_point (P.nn x) (Q.nn x) (h x)
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f:=fun x => (P.w x+2*Q.w x)/3)
    (g:=fun x => 2*(P.w x*log (P.w x/Q.w x)+Q.w x-P.w x))
    (r:=fun x => |P.w x-Q.w x|)
    (fun x _ => by have := P.nn x;have := Q.nn x; positivity)
    (fun x _ => mul_nonneg (by norm_num) (hp x).1) (fun x _ => (hp x).2)
  rw [← sum_div,sum_add_distrib,← mul_sum,P.total,Q.total,← mul_sum,sum_sub_distrib,
    sum_add_distrib,Q.total,P.total] at hh
  unfold KL Prob.avg
  linarith only [hh]

theorem Prob.pos_some (P : Prob α) : ∃ x, 0 < P.w x := by
  by_contra! h
  have hs := sum_eq_zero (s:=(univ : Finset α)) (f:=P.w)
    (fun x _ => (h x).antisymm (P.nn _))
  rw [P.total] at hs
  exact one_ne_zero hs

theorem Prob.ac_pos (h : P.ac Q) {x : α} (hx : 0 < P.w x) : 0 < Q.w x :=
  (Q.nn x).lt_of_ne (fun he => hx.ne (h x he.symm).symm)

theorem Prob.avg_congr_w (P : Prob α) {f g : α → ℝ}
    (h : ∀ x, 0 < P.w x → f x = g x) : P.avg f = P.avg g := by
  apply sum_congr rfl
  intro x _
  rcases (P.nn x).eq_or_lt with hz|hx
  · rw [← hz,zero_mul,zero_mul]
  · rw [h x hx]

theorem Prob.map_ge (P : Prob α) (f : α → β) (x : α) : P.w x ≤ (P.map f).w (f x) := by
  rw [map_w,mass_eq_sum]
  exact single_le_sum (f:=P.w) (fun j _ => P.nn j) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

theorem Prob.ac_map (h : P.ac Q) (f : α → β) : (P.map f).ac (Q.map f) := by
  intro y hy
  rw [map_w,mass_eq_sum]
  apply sum_eq_zero
  intro x hx
  apply h x
  have he : f x = y := (mem_filter.mp hx).2
  have hw := Q.map_ge f x
  rw [he,hy] at hw
  exact hw.antisymm (Q.nn x)

theorem gibbs_weight (h : P.ac Q) (f : α → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hp : ∀ x, 0 < P.w x → 0 < f x)
    (hm : Q.avg f ≤ 1) :
    P.avg (fun x => log (f x)) ≤ KL P Q := by
  have ht (x : α) :
      P.w x * log (f x) - P.w x * log (P.w x / Q.w x) ≤ Q.w x*f x-P.w x := by
    rcases (P.nn x).eq_or_lt with hz|hx
    · rw [← hz,zero_mul,zero_mul,sub_zero,sub_zero]
      exact mul_nonneg (Q.nn x) (hn x)
    have hq := Prob.ac_pos h hx
    have hfp := hp x hx
    have hy := Real.log_le_sub_one_of_pos (div_pos hfp (div_pos hx hq))
    rw [Real.log_div hfp.ne' (div_pos hx hq).ne',div_div_eq_mul_div] at hy
    have hv := mul_le_mul_of_nonneg_left hy hx.le
    rwa [mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne',mul_one,mul_comm (f x)] at hv
  have hsum := sum_le_sum (s:=univ) (fun x _ => ht x)
  simp only [sum_sub_distrib,P.total] at hsum
  unfold KL Prob.avg
  unfold Prob.avg at hm
  linarith only [hm,hsum]

theorem gibbs_log (h : P.ac Q) (f : α → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hp : ∀ x, 0 < P.w x → 0 < f x) :
    P.avg (fun x => log (f x)) - log (Q.avg f) ≤ KL P Q := by
  obtain ⟨x,hx⟩ := P.pos_some
  have hz : 0 < Q.avg f := sum_pos'
    (fun y _ => mul_nonneg (Q.nn y) (hn y))
    ⟨x,mem_univ _,mul_pos (Prob.ac_pos h hx) (hp x hx)⟩
  let g (x : α) := f x / Q.avg f
  have hg : Q.avg g ≤ 1 := by
    have hq : Q.avg g = Q.avg f / Q.avg f := by
      unfold Prob.avg g
      simp only [← sum_div, ← mul_div_assoc]
      rfl
    rw [hq,div_self hz.ne']
  have hv := gibbs_weight h g (fun x => div_nonneg (hn _) hz.le)
    (fun x hx => div_pos (hp x hx) hz) hg
  have he := P.avg_congr_w (f:=fun y => log (g y))
    (g:=fun y => log (f y)-log (Q.avg f))
    (fun y hy => Real.log_div (hp y hy).ne' hz.ne')
  rwa [he,Prob.avg_sub,Prob.avg_const] at hv

theorem gibbs (h : P.ac Q) (f : α → ℝ) :
    P.avg f - Real.log (Q.avg (fun x => Real.exp (f x))) ≤ KL P Q := by
  simpa only [Real.log_exp] using gibbs_log h (fun x => exp (f x))
    (fun x => (exp_pos _).le) (fun x _ => exp_pos _)

theorem KL_map_le (h : P.ac Q) (f : α → β) :
    KL (P.map f) (Q.map f) ≤ KL P Q := by
  let g (b : β) := (P.map f).w b / (Q.map f).w b
  have hle : (Q.map f).avg g ≤ 1 := by
    refine le_trans ?_ (P.map f).total.le
    apply sum_le_sum
    intro b _
    by_cases hz : (Q.map f).w b = 0
    · rw [hz,zero_mul];exact (P.map f).nn _
    · exact (mul_div_cancel₀ _ hz).le
  have hm := gibbs_weight h (fun x => g (f x))
    (fun x => div_nonneg ((P.map f).nn _) ((Q.map f).nn _))
    (fun x hx => div_pos (hx.trans_le (P.map_ge f x))
      ((Prob.ac_pos h hx).trans_le (Q.map_ge f x))) (by rwa [← Prob.avg_map])
  unfold KL
  rw [Prob.avg_map]
  exact hm

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

theorem Prob.ac_res {P Q : Prob (I → V)} (h : P.ac Q) (S : Finset I) :
    (P.res S).ac (Q.res S) := Prob.ac_map h _

theorem scopeKL_eq (P Q : Prob (I → V)) (S : Finset I) :
    scopeKL P Q S = KL (P.res S) (Q.res S) := by
  unfold scopeKL KL
  simp only [Prob.within_res]
  unfold Prob.res
  rw [Prob.avg_map]

theorem scopeKL_le {P Q : Prob (I → V)} (h : P.ac Q) (S : Finset I) :
    scopeKL P Q S ≤ KL P Q := by
  rw [scopeKL_eq];exact KL_map_le h _

end R3

end

/-! Finite support calculations for the one-block variational argument. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Opt

variable {α β : Type} [Fintype α] [Fintype β]
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

lemma avg_eq {P : Prob α} {f g : α → ℝ}
    (h : ∀ x, 0 < P.w x → f x = g x) : P.avg f = P.avg g :=
  le_antisymm (P.avg_mono_w fun x hx => (h x hx).le) (P.avg_mono_w fun x hx => (h x hx).ge)

lemma ac_iff {P Q : Prob α} :
    P.ac Q ↔ ∀ x, 0 < P.w x → 0 < Q.w x := by
  constructor
  · intro h x hx
    exact (Q.nn _).lt_of_ne (fun e => hx.ne' (h _ e.symm))
  · intro h x hx
    exact (P.nn x).eq_or_lt.resolve_right (fun e => (h _ e).ne' hx) |>.symm

lemma ac_map {P Q : Prob α} (h : P.ac Q) (f : α → β) : (P.map f).ac (Q.map f) := by
  intro y he
  simp only [Prob.map] at he ⊢
  have hzero := (sum_eq_zero_iff_of_nonneg (fun x _ => by
    split <;> first | exact le_rfl | exact Q.nn _)).mp he
  apply sum_eq_zero
  intro x hx
  have h₁ := hzero x hx
  split at h₁ <;> simp_all only [ite_true, ite_false]
  exact h _ h₁

lemma ac_trans {P Q R : Prob α} (h : P.ac Q) (k : Q.ac R) : P.ac R :=
  fun x hx => h x (k x hx)

lemma ac_self (P : Prob α) : P.ac P := fun _ h => h

lemma pi_ac {π σ : I → Prob V} (h : ∀ i, (π i).ac (σ i)) :
    (Prob.pi π).ac (Prob.pi σ) := by
  intro x hx
  have he : ∏ i, (σ i).w (x i) = 0 := hx
  obtain ⟨i, hi, hz⟩ := prod_eq_zero_iff.mp he
  exact prod_eq_zero hi (h i _ hz)

lemma pi_pos {π : I → Prob V} {x : I → V} (hx : 0 < (Prob.pi π).w x) (i : I) :
    0 < (π i).w (x i) := by
  refine (π i).nn _ |>.lt_of_ne ?_
  exact fun h => hx.ne' (prod_eq_zero (mem_univ i) h.symm)

lemma prob_ext {P Q : Prob α} (h : P.w = Q.w) : P = Q := by
  cases P
  cases Q
  congr

lemma mass_eq_if (P : Prob α) (D : α → Prop) [DecidablePred D] :
    P.avg (fun x => if D x then 1 else 0) = P.mass D := by
  unfold Prob.mass
  apply avg_eq
  intro x _
  by_cases h : D x <;> simp [h]

lemma marg_pi (π : I → Prob V) (i : I) : (Prob.pi π).marg i = π i := by
  suffices h : ((Prob.pi π).marg i).w = (π i).w by
    exact prob_ext h
  funext a
  rw [Prob.marg,Prob.map_w,Prob.mass]
  rw [Prob.avg_pi_apply π i (fun z => if z = a then 1 else 0)]
  simp [Prob.avg]

lemma ac_marg {P : Prob (I → V)} {π : I → Prob V}
    (h : P.ac (Prob.pi π)) (i : I) : (P.marg i).ac (π i) := by
  have k := ac_map h (fun x => x i)
  change (P.marg i).ac ((Prob.pi π).marg i) at k
  rwa [marg_pi] at k

lemma ac_pi_marg (P : Prob (I → V)) : P.ac (Prob.pi P.marg) := by
  apply ac_iff.mpr
  intro x hx
  exact prod_pos fun i _ => hx.trans_le (P.marg_ge i x)

lemma within_dep (P : Prob (I → V)) (S : Finset I) : Depends S (P.within S) := by
  intro x y h
  rw [Prob.within_res,Prob.within_res]
  exact congrArg (P.res S).w (funext fun i => h _ i.property)

lemma kernel_dep (P : Prob (I → V)) (S : Finset I) : Depends S (kernel P S) := by
  intro x y h
  rw [kernel,kernel,within_dep P S x y h]
  exact congrArg (_ / ·) (prod_congr rfl fun i hi => congrArg (P.marg i).w (h _ hi))

lemma kernel_nn (P : Prob (I → V)) (S : Finset I) (x : I → V) :
    0 ≤ kernel P S x := div_nonneg ((P.nn x).trans (P.within_ge S x))
      (prod_nonneg fun i _ => (P.marg i).nn _)

lemma kernel_pos (P : Prob (I → V)) (S : Finset I) {x : I → V} (hx : 0 < P.w x) :
    0 < kernel P S x := div_pos (P.within_pos _ hx)
      (prod_pos fun i _ => hx.trans_le (P.marg_ge i x))

lemma avg_ratio {P Q : Prob α} (h : P.ac Q) (f : α → ℝ) :
    Q.avg (fun x => P.w x / Q.w x * f x) = P.avg f := by
  apply sum_congr rfl
  intro x _
  by_cases hx : Q.w x = 0
  · simp [hx,h _ hx]
  rw [← mul_assoc,mul_div_cancel₀ _ hx]

lemma disintegrate {P Q : Prob (I → V)} (h : P.ac Q) (S : Finset I)
    {f : (I → V) → ℝ} (hf : Depends S f) :
    Q.avg (fun x => P.within S x / Q.within S x * f x) = P.avg f := by
  let W (x y : I → V) := if ∀ i ∈ S, y i = x i then (Q.within S x)⁻¹ * f x else 0
  have h1 (x : I → V) : P.avg (W x) = P.within S x / Q.within S x * f x := by
    rw [Prob.within,Prob.mass,div_eq_mul_inv,mul_assoc,← Prob.avg_mul]
    apply avg_eq
    intro y _
    unfold W
    split <;> simp_all only [one_mul,zero_mul]
  simp_rw [← h1]
  rw [Prob.avg_comm]
  apply avg_eq
  intro y hy
  have hq := Q.within_pos S (ac_iff.mp h y hy)
  have h2 (x : I → V) : W x y =
      (if ∀ i ∈ S, x i = y i then (1:ℝ) else 0) * ((Q.within S y)⁻¹ * f y) := by
    unfold W
    by_cases ht : ∀ i ∈ S, x i = y i
    · have h' : ∀ i ∈ S, y i = x i := fun i hi => (ht i hi).symm
      rw [ite_eq_left h',ite_eq_left ht,within_dep Q S x y ht,hf x y ht,one_mul]
    · have h' : ¬∀ i ∈ S, y i = x i := fun h'' => ht fun i hi => (h'' i hi).symm
      rw [ite_eq_right h',ite_eq_right ht,zero_mul]
  simp_rw [h2]
  rw [Prob.avg_mul]
  rw [mass_eq_if Q (fun x => ∀ i ∈ S, x i = y i)]
  change Q.within S y * _ = _
  rw [← mul_assoc,mul_inv_cancel₀ hq.ne',one_mul]

lemma log_bound {P : Prob α} (f : α → ℝ) (h : ∀ x, 0 < P.w x → 0 < f x) :
    P.avg (fun x => Real.log (f x)) ≤ P.avg f - 1 := by
  rw [← P.avg_one, ← P.avg_sub]
  exact P.avg_mono_w fun x hx => Real.log_le_sub_one_of_pos (h _ hx)

lemma kl_nn {P Q : Prob α} (h : P.ac Q) : 0 ≤ KL P Q := by
  have hb := log_bound (P := P) (fun x => Q.w x/P.w x)
    (fun x hx => div_pos (ac_iff.mp h x hx) hx)
  have hr : P.avg (fun x => Q.w x/P.w x) ≤ 1 := by
    rw [← Q.total, Prob.avg]
    apply sum_le_sum
    intro i _
    by_cases hi : P.w i = 0
    · simpa [hi] using Q.nn i
    · exact (mul_div_cancel₀ _ hi).le
  have hn : P.avg (fun x => Real.log (Q.w x / P.w x)) = 0 - KL P Q := by
    rw [KL,← P.avg_zero,← P.avg_sub]
    apply avg_eq
    intro i hi
    rw [Real.log_div (ac_iff.mp h i hi).ne' hi.ne',
      Real.log_div hi.ne' (ac_iff.mp h i hi).ne']
    ring
  linarith

lemma scope_ineq {P Q : Prob (I → V)} (h : P.ac Q) (S : Finset I)
    (f : (I → V) → ℝ) (hf : Depends S f) (hn : ∀ x, 0 ≤ f x)
    (hp : ∀ x, 0 < P.w x → 0 < f x) (hm : Q.avg f ≤ 1) :
    P.avg (fun x => Real.log (f x)) ≤ scopeKL P Q S := by
  let r := fun x => P.within S x / Q.within S x
  let g := fun x => f x / r x
  have hr (x) (hx : 0 < P.w x) : 0 < r x :=
    div_pos (P.within_pos _ hx) (Q.within_pos _ (ac_iff.mp h _ hx))
  have hd : Depends S g := by
    intro x y he
    simp only [g,r,hf x y he,within_dep P S x y he,within_dep Q S x y he]
  have hle : P.avg g ≤ 1 := by
    rw [← disintegrate h S hd]
    refine le_trans (Q.avg_mono (g:=f) ?_) hm
    intro x
    change r x * (f x / r x) ≤ _
    by_cases ht : r x = 0
    · simpa [ht] using hn x
    · exact (mul_div_cancel₀ _ ht).le
  have hlog := log_bound (P := P) g fun x hx => div_pos (hp x hx) (hr x hx)
  have hsum : P.avg (fun x => Real.log (g x)) =
      P.avg (fun x => Real.log (f x)) - scopeKL P Q S := by
    rw [scopeKL,← P.avg_sub]
    exact avg_eq fun x hx => Real.log_div (hp x hx).ne' (hr x hx).ne'
  linarith

lemma mut_nonneg (P : Prob (I → V)) (S : Finset I) : 0 ≤ mutInfo P S := by
  have h := scope_ineq (ac_pi_marg P) S (fun _ => 1) (by intros _ _ _;rfl)
    (by simp) (by simp) (by simp [Prob.avg_one])
  simpa only [scopeKL,Prob.within_pi,Real.log_one,Prob.avg_zero,kernel,mutInfo] using h

lemma scope_chain {P : Prob (I → V)} {π : I → Prob V} (h : P.ac (Prob.pi π))
    (S : Finset I) :
    scopeKL P (Prob.pi π) S = mutInfo P S + ∑ i ∈ S, KL (P.marg i) (π i) := by
  have he (i : I) : KL (P.marg i) (π i) =
      P.avg (fun x => Real.log ((P.marg i).w (x i) / (π i).w (x i))) := by
    rw [KL,Prob.marg,Prob.avg_map]
  simp_rw [he]
  rw [← P.avg_sum S (fun i x => Real.log ((P.marg i).w (x i) / (π i).w (x i))),
    mutInfo,← P.avg_add,scopeKL]
  apply avg_eq
  intro x hx
  have hp := P.within_pos S hx
  have hu (i : I) : 0 < (P.marg i).w (x i) := hx.trans_le (P.marg_ge i x)
  have hv (i : I) := pi_pos (ac_iff.mp h x hx) i
  rw [Prob.within_pi,kernel, Real.log_div hp.ne' (prod_pos fun i _ => hv i).ne',
    Real.log_div hp.ne' (prod_pos fun i _ => hu i).ne',
    Real.log_prod (fun i _ => (hv i).ne'),Real.log_prod (fun i _ => (hu i).ne')]
  simp_rw [Real.log_div (hu _).ne' (hv _).ne']
  rw [sum_sub_distrib]
  ring

lemma TC_chain {P : Prob (I → V)} {π : I → Prob V} (h : P.ac (Prob.pi π)) :
    KL P (Prob.pi π) = TC P + ∑ i, KL (P.marg i) (π i) := by
  have he (i : I) : KL (P.marg i) (π i) =
      P.avg (fun x => Real.log ((P.marg i).w (x i) / (π i).w (x i))) := by
    rw [KL,Prob.marg,Prob.avg_map]
  simp_rw [he]
  rw [← P.avg_sum univ (fun i x => Real.log ((P.marg i).w (x i) / (π i).w (x i))),
    TC,KL,KL,← P.avg_add]
  apply avg_eq
  intro x hx
  have hu (i : I) : 0 < (P.marg i).w (x i) := hx.trans_le (P.marg_ge i x)
  have hv (i : I) := pi_pos (ac_iff.mp h x hx) i
  rw [Real.log_div hx.ne' (ac_iff.mp h x hx).ne',
    Real.log_div hx.ne' (ac_iff.mp (ac_pi_marg P) x hx).ne']
  simp only [Prob.pi]
  rw [Real.log_prod (fun i _ => (hv i).ne'),Real.log_prod (fun i _ => (hu i).ne')]
  simp_rw [Real.log_div (hu _).ne' (hv _).ne']
  rw [sum_sub_distrib]
  ring

end R3.Opt

end

/-! Elementary mass identities for the surviving histories in Sections 5–7
of the manuscript submitted by Ryan Alweiss, Hexagon 2612.02598v2. -/
noncomputable section
open scoped Classical
open Finset

namespace R3.PathBundle
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
  {B : PathBundle I V} {P : Prob (I → V)} {E : Finset (Finset I)}

lemma Masks.edge_mask (h : B.Masks E) (z : B.Ω) {e : Finset I} (he : e ∈ E) :
    Mask (B.edge z e) := by
  intro x
  simpa only [Real.exp_zero] using (h.2.1 z e he).2 x

lemma Masks.lik_mask (h : B.Masks E) (z : B.Ω) : Mask (B.lik E z) := by
  intro x
  have hl : 0 ≤ ∏ i, B.single z i (x i) :=
    prod_nonneg fun i _ => (h.1 z i _).1
  have hr : 0 ≤ mulF (B.edge z) E x :=
    prod_nonneg fun _ he => (h.edge_mask z he x).1
  refine ⟨mul_nonneg hl hr, ?_⟩
  apply (mul_le_mul _ _ hr zero_le_one).trans_eq (one_mul (1:ℝ))
  · exact prod_le_one₀ (fun i _ => (h.1 z i (x i)).1) (fun i _ => (h.1 z i (x i)).2)
  · exact prod_le_one₀ (fun _ he => (h.edge_mask z he x).1) (fun _ he => (h.edge_mask z he x).2)

lemma xi_nonneg (B : PathBundle I V) (x : I → V) : 0 ≤ B.xi x :=
  sum_nonneg fun z _ => mul_nonneg (B.pos z).le ((B.Q z).nn x)

lemma xi_total (B : PathBundle I V) : ∑ x, B.xi x = B.wsum := by
  unfold xi wsum
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by rw [← mul_sum, (B.Q z).total, mul_one]

lemma xi_test (B : PathBundle I V) (r : (I → V) → ℝ) :
    (∑ z, B.w z * (B.Q z).avg r) = ∑ x, B.xi x * r x := by
  unfold Prob.avg xi
  simp only [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

lemma xi_le_of {u : B.Ω → (I → V) → ℝ} (hs : ∀ x, ∑ z, u z x ≤ 1)
    (hd : ∀ z x, B.w z * (B.Q z).w x ≤ u z x * P.w x) (x : I → V) :
    B.xi x ≤ P.w x := by
  apply (sum_le_sum fun z _ => hd z x).trans
  rw [← sum_mul]
  exact mul_le_of_le_one_left (P.nn _) (hs x)

lemma wsum_le_of (h : ∀ x, B.xi x ≤ P.w x) : B.wsum ≤ 1 :=
  B.xi_total.symm.le.trans ((sum_le_sum fun x _ => h x).trans_eq P.total)

lemma w_le (B : PathBundle I V) (z : B.Ω) : B.w z ≤ B.wsum :=
  single_le_sum (s := univ) (f := B.w) (fun i _ => (B.pos i).le) (mem_univ z)

lemma Dom.xi_le (hd : B.Dom P E) (hm : B.Masks E) (x : I → V) : B.xi x ≤ P.w x :=
  xi_le_of hm.2.2 hd x

lemma Dom.wsum_le (hd : B.Dom P E) (hm : B.Masks E) : B.wsum ≤ 1 :=
  wsum_le_of (hd.xi_le hm)

lemma Dom.support (hd : B.Dom P E) (z : B.Ω) (x : I → V)
    (hx : 0 < (B.Q z).w x) : 0 < P.w x ∧ 0 < B.lik E z x := by
  have hp := (mul_pos (B.pos z) hx).trans_le (hd z x)
  have hl := pos_of_mul_pos_left hp (P.nn x)
  exact ⟨pos_of_mul_pos_right hp hl.le, hl⟩

lemma Dom.zero_of_zero (hd : B.Dom P E) (z : B.Ω) (x : I → V)
    (hx : P.w x = 0 ∨ B.lik E z x = 0) : (B.Q z).w x = 0 := by
  by_contra hn
  obtain ⟨h1,h2⟩ := hd.support z x (lt_of_le_of_ne ((B.Q z).nn x) (Ne.symm hn))
  exact hx.elim h1.ne' h2.ne'

lemma Dom.ac (hd : B.Dom P E) (z : B.Ω) : (B.Q z).ac P :=
  fun x hx => hd.zero_of_zero z x (Or.inl hx)

end R3.PathBundle

end

/-! Inputs to a change of priors and the contracts for a single site.
See Hexagon 2612.02598v2, §§7 and 12. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Transfer

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : OptProblem I V}

def interchangeable (A : OptProblem I V) : Prop :=
  ∀ x : I → V, (∀ y ∈ A.future, ∃ (z : I → V) (v : I), v ∈ A.future ∧ A.hard z ∧
    (∀ i ∈ A.old, z i = x i) ∧ z v = x y) → A.hard x

structure Rates (p k : ℕ) (F : Finset I) (α : I → ℝ) : Prop where
  lo : ∀ i, Params.alphaTwo p k ≤ α i
  hi : ∀ i, α i ≤ Params.alphaPacket p
  same : ∀ i ∈ F, ∀ j ∈ F, α i = α j

structure Pre (p k : ℕ) (Z : OptResult A) : Prop where
  sz : A.t = Params.t p
  be : A.β = Params.beta p
  gap : A.g = Params.gap p
  eta : A.η = Params.eta p
  ref : A.γ = Params.refresh p
  ord : A.ω = 0
  rates : Rates p k A.future A.α
  old : ∀ e ∈ pairs A.old, A.L e = Params.oldCap p
  arm : ∀ i ∈ A.old, ∀ y ∈ A.future, A.L {i,y} ≤ Params.mixedCap p
  same : ∀ i ∈ A.old, ∀ y ∈ A.future, ∀ z ∈ A.future, A.L {i,y} = A.L {i,z}
  swap : interchangeable A
  cost : Z.E ≤ Params.energy p k

def arms (O : Finset I) (y : I) : Finset (Finset I) :=
  O.image fun i => {i,y}

def raw₀ (Z : OptResult A) (y : I) (x : I → V) : ℝ :=
  Real.log (Z.Q.within (insert y A.old) x / Z.Γ (insert y A.old) x)

def raw₁ (Z : OptResult A) (y : I) (x : I → V) : ℝ :=
  Real.log (Z.Q.within (insert y A.old) x /
    (Z.Q.within A.old x * (Z.ν y).w (x y) * mulF Z.K (arms A.old y) x))

def oldLogs (Z : OptResult A) (x : I → V) : ℝ :=
  ∑ e ∈ pairs A.old, max 0 (Real.log (Z.K e x))

def J (Z : OptResult A) (y : I) : (I → V) → ℝ :=
  score A.future.card A.g (raw₀ Z y) (raw₁ Z y) (oldLogs Z)

def inpCaps (p : ℕ) (Z : OptResult A) (y : I) (x : I → V) : Prop :=
  A.g * oldLogs Z x ≤ sc p 165 ∧
    ∀ i ∈ A.old, Real.log (Z.K {i,y} x) ≤ A.L {i,y} + sc p 165

def onPair (i y : I) (x z : I → V) : Prop := z i = x i ∧ z y = x y

def base₀ (Z : OptResult A) (i y : I) (x : I → V) : ℝ :=
  (Prob.pi Z.ν).avg fun z =>
    if onPair i y x z then kg Z.K (insert y A.old) z else 0

def base₁ (Z : OptResult A) (i y : I) (x : I → V) : ℝ :=
  Z.Q.avg fun z => (Z.ν y).avg fun v =>
    if onPair i y x (Function.update z y v)
      then mulF Z.K (arms A.old y) (Function.update z y v) else 0

def basic (p : ℕ) (Z : OptResult A) (y i : I) (x : I → V) : Prop :=
  let m := Z.Q.within {i,y} x
  0 < m ∧ base₀ Z i y x ≤ (1+(sc p 162)⁻¹)*m ∧
    base₁ Z i y x ≤ (1+(sc p 162)⁻¹)*m ∧ Z.Qtilde.within {i,y} x ≤ 2*m ∧
    Z.Q.mass (fun z => onPair i y x z ∧ ¬ inpCaps p Z y z) ≤ (sc p 164)⁻¹*m ∧
    (Prob.pi Z.ν).avg (fun z => kg Z.K A.old (Function.update z i (x i))) ≤ 2

structure Valid (p : ℕ) (Z : OptResult A) (S : Sender Z.Q A.future) : Prop where
  select : ∀ y ∈ A.future, Z.Q.avg (J Z S.sel) ≤ Z.Q.avg (J Z y)
  stamp : ∀ i ∈ A.old, ∀ x : I → V, S.gate i (x S.sel) (x i) →
    basic p Z S.sel i x ∧
      Z.Q.avg (fun z => if onPair i S.sel x z then J Z S.sel z else 0) ≤
        (Z.E + (sc p 141)⁻¹) * Z.Q.within {i,S.sel} x

/-- All futures in one target block use the same prior. -/
structure Prior (p : ℕ) (F : Finset I) (ref π : I → Prob V) (α : I → ℝ) : Prop where
  shift : ∀ i, (π i).dom (sc p 700 / α i) (ref i)
  same : ∀ i ∈ F, ∀ j ∈ F, π i = π j

def source (Z : OptResult A) (y : I) (i : I) : Prob V :=
  if i ∈ A.future then Z.ν y else Z.ν i

def bump (p : ℕ) (A : OptProblem I V) (e : Finset I) : ℝ :=
  if e ⊆ A.old then A.L e else A.L e + sc p 220

def renew (p : ℕ) (A : OptProblem I V) (π : I → Prob V) (α : I → ℝ) : OptProblem I V :=
  { A with π := π, α := α, L := bump p A, ω := 0, targets := ∅ }

def Changed (p : ℕ) (Z : OptResult A) (y : I) (α : I → ℝ) (cost : ℝ) : Prop :=
  ∃ π : I → Prob V, Prior p A.future (source Z y) π α ∧
    ∃ W : OptResult (renew p A π α), W.E ≤ cost

end R3.Transfer

end

/-! Price certificates and changes of base law. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Opt

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {π σ : I → Prob V} {e : Finset I} {c : ℝ} {b : I → ℝ}
variable {M N : (I → V) → ℝ}

def PriceNorm (π : I → Prob V) (e : Finset I) (c : ℝ) (b : I → ℝ)
    (M : (I → V) → ℝ) : Prop :=
  ∀ f : I → V → ℝ, (∀ i ∈ e, ∀ a, 0 ≤ f i a) → (∀ i ∈ e, (π i).avg (f i) = 1) →
    (Prob.pi π).avg (fun x => M x * ∏ i ∈ e, (f i (x i)) ^ (1-b i/c)) ≤ 1

theorem price_one (π : I → Prob V) (e : Finset I) (hc : 0 ≤ c) (hb : ∀ i ∈ e, 0 ≤ b i) :
    Price π e c b (fun _ => 1) := by
  intro P hp _
  simp only [Real.log_one,Prob.avg_zero,mul_zero]
  exact add_nonneg (mul_nonneg hc (mut_nonneg P _))
    (sum_nonneg fun i hi => mul_nonneg (hb _ hi) (kl_nn (ac_marg hp _)))

theorem Price.lower (h : Price π e c b M) (hc : 0 ≤ c) (hMN : ∀ x, N x ≤ M x) :
    Price π e c b N := by
  intro P hp hn
  exact (mul_le_mul_of_nonneg_left
    (P.avg_mono_w fun x hx => Real.log_le_log (hn x hx) (hMN x)) hc).trans
      (h P hp fun x hx => (hn x hx).trans_le (hMN x))

theorem Price.raise (h : Price π e c b M) {d : I → ℝ} (hbd : ∀ i ∈ e, b i ≤ d i) :
    Price π e c d M := by
  intro P hp hm
  refine (h P hp hm).trans (add_le_add (le_refl _) (sum_le_sum ?_))
  exact fun i hi => mul_le_mul_of_nonneg_right (hbd i hi) (kl_nn (ac_marg hp i))

theorem price_of_norm (hc : 0 < c) (hd : Depends e M) (hn : ∀ x, 0 ≤ M x)
    (h : PriceNorm π e c b M) : Price π e c b M := by
  intro P hp hm
  let f := fun i a => (P.marg i).w a / (π i).w a
  let g := fun x : I → V => M x * ∏ i ∈ e, f i (x i) ^ (1-b i/c)
  have hf (i : I) (a : V) : 0 ≤ f i a := div_nonneg ((P.marg i).nn _) ((π i).nn _)
  have hnorm (i : I) : (π i).avg (f i) = 1 := by
    simpa only [mul_one,Prob.avg_one] using avg_ratio (ac_marg hp i) (fun _ => 1)
  have hg : Depends e g := by
    intro x y he
    unfold g
    rw [hd x y he]
    exact congrArg (_ * ·) (prod_congr rfl fun i hi => by rw [he i hi])
  have hfpos (x : I → V) (hx : 0 < P.w x) (i : I) : 0 < f i (x i) :=
    div_pos (hx.trans_le (P.marg_ge _ _)) (pi_pos (ac_iff.mp hp _ hx) i)
  have hg₁ (x) : 0 ≤ g x :=
    mul_nonneg (hn _) (prod_nonneg fun i _ => Real.rpow_nonneg (hf _ _) _)
  have hg₂ (x) (hx : 0 < P.w x) : 0 < g x :=
    mul_pos (hm _ hx) (prod_pos fun i _ => Real.rpow_pos_of_pos (hfpos _ hx _) _)
  have hle := scope_ineq hp e g hg hg₁ hg₂ (h f (fun i _ => hf i) (fun i _ => hnorm i))
  have he : P.avg (fun x => Real.log (g x)) =
      P.avg (fun x => Real.log (M x)) +
      ∑ i ∈ e, (1-b i/c) * KL (P.marg i) (π i) := by
    have hlog (i : I) : KL (P.marg i) (π i) =
        P.avg (fun x => Real.log (f i (x i))) := by
      rw [KL,Prob.marg,Prob.avg_map]
      rfl
    simp_rw [hlog,← Prob.avg_const_mul]
    rw [← P.avg_sum e (fun i x => (1-b i/c) * Real.log (f i (x i))),← P.avg_add]
    apply avg_eq
    intro x hx
    unfold g
    rw [Real.log_mul (hm _ hx).ne'
      (prod_pos fun i _ => Real.rpow_pos_of_pos (hfpos x hx _) _).ne',
      Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hfpos x hx _) _).ne')]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => Real.log_rpow (hfpos x hx _) _)
  rw [he,scope_chain hp] at hle
  have hx : c * (∑ i ∈ e, (1-b i/c) * KL (P.marg i) (π i)) =
      c * (∑ i ∈ e, KL (P.marg i) (π i)) - ∑ i ∈ e, b i * KL (P.marg i) (π i) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    field_simp
  linarith [mul_le_mul_of_nonneg_left hle hc.le]

theorem Price.rebased (h : Price π e c b M) (hc : 0 < c) (hs : ∀ i, (σ i).ac (π i)) :
    Price σ e c b (rebase π σ e c b M) := by
  intro P hp hm
  have hp' := ac_trans hp (pi_ac hs)
  have hm' (x) (hx : 0 < P.w x) : 0 < M x :=
    pos_of_mul_pos_left (hm x hx) (Real.exp_pos _).le
  have hlog (i : I) : KL (P.marg i) (π i) - KL (P.marg i) (σ i) =
      P.avg (fun x => Real.log ((σ i).w (x i) / (π i).w (x i))) := by
    rw [KL,KL,Prob.marg,Prob.avg_map,Prob.avg_map,← Prob.avg_sub]
    apply avg_eq
    intro x hx
    have hv := pi_pos (ac_iff.mp hp x hx) i
    have hu := pi_pos (ac_iff.mp hp' x hx) i
    have hq := hx.trans_le (P.marg_ge i x)
    simp only [Prob.marg] at hq
    rw [Real.log_div hq.ne' hu.ne', Real.log_div hq.ne' hv.ne',
      Real.log_div hv.ne' hu.ne']
    ring
  have he : P.avg (fun x => Real.log (rebase π σ e c b M x)) =
      P.avg (fun x => Real.log (M x)) -
      ∑ i ∈ e, b i/c * (KL (P.marg i) (π i) - KL (P.marg i) (σ i)) := by
    simp_rw [hlog,← Prob.avg_const_mul]
    rw [← P.avg_sum e (fun i x => b i/c * Real.log ((σ i).w (x i) / (π i).w (x i))),
      ← P.avg_sub]
    apply avg_eq
    intro x hx
    rw [rebase,Real.log_mul (hm' x hx).ne' (Real.exp_pos _).ne',Real.log_exp,sub_eq_add_neg]
  have hx : c * (∑ i ∈ e, b i/c * (KL (P.marg i) (π i) - KL (P.marg i) (σ i))) =
      (∑ i ∈ e, b i * KL (P.marg i) (π i)) - ∑ i ∈ e, b i * KL (P.marg i) (σ i) := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc,mul_div_cancel₀ _ hc.ne',mul_sub]
  rw [he,mul_sub,hx]
  linarith [h P hp' hm']


theorem Opt.pair_avg (π : I → Prob V) {i j : I} (hij : i ≠ j) (f : V → V → ℝ) :
    (Prob.pi π).avg (fun x => f (x i) (x j)) =
      ((π i).prod (π j)).avg (fun z => f z.1 z.2) := by
  rw [← Prob.avg_pi_splice π {i}, Prob.avg_prod]
  simp only [splice, mem_singleton, ite_true, ite_eq_right (Ne.symm hij)]
  simp_rw [Prob.avg_pi_apply π j]
  exact Prob.avg_pi_apply π i (fun x => (π j).avg (f x))

theorem price_of_pair_norm {i j : I} (hij : i ≠ j) (hc : 0 < c)
    (K : V → V → ℝ) (hn : ∀ x y, 0 ≤ K x y)
    (h : ∀ f g : V → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      (π i).avg f = 1 → (π j).avg g = 1 →
      ((π i).prod (π j)).avg (fun z => K z.1 z.2 * (f z.1)^(1-b i/c) *
        (g z.2)^(1-b j/c)) ≤ 1) :
    Price π {i,j} c b (fun x => K (x i) (x j)) := by
  apply price_of_norm hc _ (fun _ => hn _ _)
  · intro f hf hh
    have h₁ := h (f i) (f j) (hf i (by simp)) (hf j (by simp)) (hh i (by simp)) (hh j (by simp))
    simp only [prod_insert (show i ∉ ({j}:Finset I) by simpa using hij),prod_singleton,
      ← mul_assoc]
    rw [pair_avg π hij (fun x y => K x y * f i x ^ (1-b i/c) * f j y ^ (1-b j/c))]
    exact h₁
  · intro x y he
    exact congrArg₂ K (he i (by simp)) (he j (by simp))

theorem Price.avg_le_one (h : Price π e c b M) (hc : 0 < c)
    (hb : ∀ i ∈ e, b i ≤ c) (hn : ∀ x, 0 ≤ M x) : (Prob.pi π).avg M ≤ 1 := by
  let Z := (Prob.pi π).avg M
  by_contra! hg
  have hz : 1 < Z := hg
  have hz₀ := zero_lt_one.trans hz
  let P : Prob (I → V) := {
    w := fun x => (Prob.pi π).w x * M x / Z
    nn := fun _ => div_nonneg (mul_nonneg ((Prob.pi π).nn _) (hn _)) hz₀.le
    total := by rw [← sum_div]; exact div_self hz₀.ne'
  }
  have hP : P.ac (Prob.pi π) := by
    intro x hx
    simp [P,hx]
  have hpos (x) (hx : 0 < P.w x) : 0 < M x := by
    refine (hn _).lt_of_ne ?_
    exact fun he => hx.ne' (by simp [P,← he])
  have hkl : KL P (Prob.pi π) = P.avg (fun x => Real.log (M x)) - Real.log Z := by
    rw [KL,← P.avg_const (Real.log Z), ← P.avg_sub]
    apply avg_eq
    intro x hx
    have hπ := Prob.ac_pos hP hx
    rw [← Real.log_div (hpos x hx).ne' hz₀.ne']
    congr 1
    change ((Prob.pi π).w x * M x / Z) / (Prob.pi π).w x = _
    field_simp
  have hcmp : c * P.avg (fun x => Real.log (M x)) ≤ c * KL P (Prob.pi π) := by
    refine (h P hP hpos).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (scopeKL_le hP e) hc.le))
    rw [scope_chain hP, mul_add, mul_sum]
    exact add_le_add (le_refl _) (sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hb i hi) (KL_nonneg (ac_marg hP i)))
  have hle := le_of_mul_le_mul_left hcmp hc
  linarith [Real.log_pos hz]

end R3

end

/-! Bounds for the discounted field score and certificates for trial energies. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Opt

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

namespace OptProblem
variable {A : OptProblem I V}

theorem Good.c_pos (h : A.Good) (e : Finset I) : 0 < A.c e := by
  unfold c
  split <;> linarith [h.gap.2,h.beta.1]

theorem Good.c_le (h : A.Good) (e : Finset I) : A.c e ≤ A.β := by
  unfold c
  split <;> linarith [h.gap.1]

theorem Good.t_pos (h : A.Good) : 0 < A.t :=
  lt_of_le_of_lt (Nat.zero_le _) h.size

theorem Good.b_pos (h : A.Good) (i : I) : 0 < A.b i :=
  div_pos (h.small i).1 (by exact_mod_cast h.t_pos)

theorem Good.b_le (h : A.Good) (i : I) (e : Finset I) : A.b i ≤ A.c e := by
  have h₁ : (1 : ℝ) ≤ A.t := by exact_mod_cast h.t_pos
  refine (div_le_self (h.small i).1.le h₁).trans ?_
  unfold c
  split <;> linarith [h.gap.2,h.beta.1,(h.small i).2]

theorem one_field (A : OptProblem I V) : A.field (fun _ _ => 1) :=
  fun _ _ => ⟨fun _ _ _ => rfl,fun _ => ⟨zero_le_one,le_rfl⟩⟩

theorem norm_one (A : OptProblem I V) : A.norm (fun _ _ => 1) = 1 := by
  unfold norm mulF
  simp only [prod_const_one,Prob.avg_one]

theorem one_adm (A : OptProblem I V) (Q : Prob (I → V)) :
    A.admissible Q (fun _ _ => 1) := by
  exact ⟨A.one_field, by rw [norm_one];norm_num, fun _ _ _ _ => zero_lt_one⟩

theorem one_score (A : OptProblem I V) (Q : Prob (I → V)) :
    A.score Q (fun _ _ => 1) = 0 := by
  unfold score logH
  simp [norm_one, Prob.avg_zero]

theorem one_template (h : A.Good) : A.template (fun _ _ => 1) :=
  fun e he => ⟨fun _ _ _ => rfl,
    fun _ => ⟨zero_le_one, Real.one_le_exp_iff.mpr (h.caps e he)⟩,
    price_one _ _ (h.c_pos _).le (fun i _ => (h.b_pos i).le)⟩

theorem weight_mask {H : Fac I V} (h : A.field H) : Mask (mulF H A.scopes) :=
  fun x => ⟨prod_nonneg fun _ hi => ((h _ hi).2 x).1,
    prod_le_one₀ (fun _ hi => ((h _ hi).2 x).1) (fun _ hi => ((h _ hi).2 x).2)⟩

theorem score_upper {Q : Prob (I → V)} (hc : Q.ac A.prior)
    {H : Fac I V} (hh : A.admissible Q H) :
    A.score Q H ≤ A.D₀ Q + A.η * Real.log (A.norm H) := by
  have hb := gibbs_log hc (mulF H A.scopes) (fun x => (weight_mask hh.1 x).1)
    (fun x hx => prod_pos (fun i hi => hh.2.2 x hx i hi))
  have he : Q.avg (fun x => Real.log (mulF H A.scopes x)) = Q.avg (A.logH H) :=
    avg_eq fun x hx => Real.log_prod (fun i hi => (hh.2.2 x hx i hi).ne')
  rw [he] at hb
  change _ - Real.log (A.norm H) ≤ A.D₀ Q at hb
  unfold score
  linarith

theorem score_le_D₀ (h : A.Good) {Q : Prob (I → V)} (hc : Q.ac A.prior)
    {H : Fac I V} (hh : A.admissible Q H) : A.score Q H ≤ A.D₀ Q := by
  have hnorm : A.norm H ≤ 1 := A.prior.avg_le fun x => (weight_mask hh.1 x).2
  exact (score_upper hc hh).trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos h.eta.1.le (Real.log_nonpos hh.2.1.le hnorm)))

theorem score_le_G₀ (h : A.Good) {Q : Prob (I → V)} (hc : Q.ac A.prior)
    {H : Fac I V} (hh : A.admissible Q H) : A.score Q H ≤ A.G₀ Q := by
  apply le_csSup _ (show A.score Q H ∈ {r | ∃ K, A.admissible Q K ∧ r = A.score Q K}
    from ⟨H,hh,rfl⟩)
  refine ⟨A.D₀ Q, ?_⟩
  rintro _ ⟨K,hK,rfl⟩
  exact score_le_D₀ h hc hK

theorem G₀_nonneg (h : A.Good) {Q : Prob (I → V)} (hc : Q.ac A.prior) : 0 ≤ A.G₀ Q :=
  (A.one_score Q).symm.le.trans (score_le_G₀ h hc (A.one_adm Q))

theorem G₀_le_D₀ (h : A.Good) {Q : Prob (I → V)} (hc : Q.ac A.prior) :
    A.G₀ Q ≤ A.D₀ Q := by
  refine csSup_le ⟨_,_,A.one_adm Q,rfl⟩ ?_
  rintro _ ⟨H,hh,rfl⟩
  exact score_le_D₀ h hc hh

theorem energy_le (A : OptProblem I V) (h : A.Good) {Q : Prob (I → V)}
    (hc : Q.ac A.prior) {H : Fac I V} (hh : A.admissible Q H) (M : Fac I V) :
    A.energy Q M ≤ A.valueAt Q M (A.score Q H) := by
  have ht := mul_le_mul_of_nonneg_left (score_le_G₀ h hc hh)
    (show 0 ≤ 1-A.β by linarith [h.beta.2])
  unfold energy valueAt
  linarith

theorem value_identity {Q : Prob (I → V)} (hc : Q.ac A.prior) (M : Fac I V) (r : ℝ) :
    A.valueAt Q M r =
      (1-A.β)*(A.D₀ Q-r) + A.β*TC Q +
        ∑ i, A.α i * KL (Q.marg i) (A.π i) - Q.avg (A.charge M) := by
  unfold valueAt D₀ prior
  rw [TC_chain (π:=A.π) hc]
  simp only [sub_mul,sum_sub_distrib,← mul_sum]
  ring

def maxCharge (A : OptProblem I V) : ℝ := ∑ e ∈ A.edges, A.c e * A.L e

theorem charge_le (h : A.Good) (T : OptTrial A) :
    T.Q.avg (A.charge T.M) ≤ A.maxCharge := by
  rw [← T.Q.avg_const A.maxCharge]
  refine T.Q.avg_mono_w fun x hx => sum_le_sum (fun e he => ?_)
  exact mul_le_mul_of_nonneg_left
    ((Real.log_le_log (T.pos x hx e he) ((T.price e he).2.1 x).2).trans_eq (Real.log_exp _))
    (h.c_pos e).le

theorem value_lower (h : A.Good) (T : OptTrial A) {H : Fac I V}
    (hh : A.admissible T.Q H) :
    (1-A.β)*A.η*(-Real.log (A.norm H)) - A.maxCharge ≤
      A.valueAt T.Q T.M (A.score T.Q H) + A.penalty T.Q := by
  have ht : 0 ≤ A.penalty T.Q :=
    mul_nonneg h.omega (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  have htc : 0 ≤ TC T.Q := KL_nonneg (ac_pi_marg _)
  have hs : 0 ≤ ∑ i, A.α i * KL (T.Q.marg i) (A.π i) :=
    sum_nonneg fun i _ => mul_nonneg (h.small i).1.le (KL_nonneg (ac_marg T.ac i))
  have hu := mul_le_mul_of_nonneg_left (score_upper T.ac hh)
    (show 0 ≤ 1-A.β by linarith [h.beta.2])
  rw [value_identity T.ac]
  linarith only [ht,hs,hu,charge_le h T,mul_nonneg h.beta.1.le htc]

end OptProblem

theorem OptResult.R_nonneg {A : OptProblem I V} (Z : OptResult A) : 0 ≤ Z.R :=
  sub_nonneg.mpr (OptProblem.G₀_le_D₀ Z.good Z.ac)

end R3

end

/-! A closed formulation of the logarithmic objective. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3.Opt

variable {α : Type} [Fintype α]
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def tangent (f t : α → ℝ) (x : α) : ℝ := t x + f x * Real.exp (-t x) - 1

theorem tangent_iff {P : Prob α} {f : α → ℝ} {d : ℝ} (hn : ∀ x, 0 ≤ f x) :
    (∀ t, d ≤ P.avg (tangent f t)) ↔
      (∀ x, 0 < P.w x → 0 < f x) ∧ d ≤ P.avg (fun x => Real.log (f x)) := by
  constructor
  · intro h
    have hp (x) (hx : 0 < P.w x) : 0 < f x := by
      by_contra! hg
      have hz := le_antisymm hg (hn x)
      let u := fun y => f y - 1
      let a := (P.avg u - d + 1) / P.w x
      let t := fun y => if x = y then -a else 0
      have he : P.avg (tangent f t) = P.avg u - P.w x * a := by
        have hl (y : α) : tangent f t y = u y - (if x = y then a else 0) := by
          by_cases hc : x = y
          · subst y
            simp [u,t,tangent,hz]
            ring
          · simp [u,t,tangent,hc]
        rw [show tangent f t = (fun y => u y - if x = y then a else 0) from funext hl]
        rw [Prob.avg_sub]
        simp [Prob.avg,mul_ite]
      have hd := h t
      rw [he, show P.w x * a = P.avg u - d + 1 from mul_div_cancel₀ _ hx.ne'] at hd
      linarith
    refine ⟨hp,(h (fun x => Real.log (f x))).trans_eq ?_⟩
    apply avg_eq
    intro x hx
    simp only [tangent,Real.exp_neg,Real.exp_log (hp x hx),mul_inv_cancel₀ (hp x hx).ne',add_sub_cancel_right]
  · rintro ⟨hp,hd⟩ t
    refine hd.trans (P.avg_mono_w fun x hx => ?_)
    have he := Real.add_one_le_exp (Real.log (f x) + -t x)
    rw [Real.exp_add, Real.exp_log (hp x hx)] at he
    unfold tangent
    linarith

namespace Bundle
variable (A : OptProblem I V)

def weight (M H : Fac I V) (x : I → V) : ℝ :=
  mulF H A.scopes x ^ (1-A.β) * ∏ e ∈ A.edges, (M e x) ^ (A.c e)

def base (θ : ℝ) (P : Prob (I → V)) (H : Fac I V) : ℝ :=
  A.D₀ P + (1-A.β)*(1-A.η)*Real.log (max θ (A.norm H)) -
    (∑ i, (A.β-A.α i) * KL (P.marg i) (A.π i)) + A.penalty P

def val (P : Prob (I → V)) (M H : Fac I V) : ℝ :=
  A.valueAt P M (A.score P H) + A.penalty P

variable {A} {P : Prob (I → V)} {M H : Fac I V}

theorem nn (ht : A.template M) (hh : A.field H) (x : I → V) :
    0 ≤ weight A M H x :=
  mul_nonneg (Real.rpow_nonneg (OptProblem.weight_mask hh x).1 _)
    (prod_nonneg fun e he => Real.rpow_nonneg (((ht e he).2.1 x).1) _)

theorem positive (h : A.Good) (ht : A.template M) (hh : A.field H) (x : I → V) :
    0 < weight A M H x ↔
      (∀ e ∈ A.edges, 0 < M e x) ∧ (∀ S ∈ A.scopes, 0 < H S x) := by
  constructor
  · intro hp
    constructor
    · intro e he
      refine ((ht e he).2.1 x).1.lt_of_ne ?_
      intro hz
      have he' : ∏ i ∈ A.edges, (M i x) ^ A.c i = 0 :=
        prod_eq_zero he (by rw [← hz,Real.zero_rpow (h.c_pos _).ne'])
      exact hp.ne' (by rw [weight,he',mul_zero])
    · intro S hs
      refine ((hh S hs).2 x).1.lt_of_ne ?_
      intro hz
      have he : mulF H A.scopes x = 0 := prod_eq_zero hs hz.symm
      exact hp.ne' (by rw [weight,he,Real.zero_rpow (by linarith [h.beta.2]),zero_mul])
  · rintro ⟨hm,hs⟩
    exact mul_pos (Real.rpow_pos_of_pos (prod_pos hs) _)
      (prod_pos fun i hi => Real.rpow_pos_of_pos (hm i hi) _)

theorem val_eq {θ : ℝ} (hz : θ ≤ A.norm H)
    (hm : ∀ x, 0 < P.w x → ∀ e ∈ A.edges, 0 < M e x)
    (hh : ∀ x, 0 < P.w x → ∀ S ∈ A.scopes, 0 < H S x) :
    val A P M H = base A θ P H - P.avg (fun x => Real.log (weight A M H x)) := by
  have he : P.avg (fun x => Real.log (weight A M H x)) =
      (1-A.β) * P.avg (A.logH H) + P.avg (A.charge M) := by
    rw [← P.avg_const_mul,← P.avg_add]
    apply avg_eq
    intro x hx
    have hr : 0 < mulF H A.scopes x := prod_pos (hh x hx)
    have ht : ∀ e ∈ A.edges, 0 < (M e x)^A.c e :=
      fun e he => Real.rpow_pos_of_pos (hm x hx e he) _
    rw [weight,Real.log_mul (Real.rpow_pos_of_pos hr _).ne' (prod_pos ht).ne',
      Real.log_rpow hr,Real.log_prod (fun i hi => (ht i hi).ne')]
    unfold mulF OptProblem.logH OptProblem.charge
    rw [Real.log_prod (fun i hi => (hh x hx i hi).ne')]
    congr 1
    exact sum_congr rfl fun i hi => Real.log_rpow (hm x hx i hi) _
  rw [he]
  unfold val base OptProblem.valueAt OptProblem.score
  rw [max_eq_right hz]
  ring

theorem lower {θ : ℝ} (h : A.Good) (ht : A.template M) (hh : A.field H)
    (hz : θ ≤ A.norm H) (r : ℝ) :
    (∀ t, base A θ P H - r ≤ P.avg (tangent (weight A M H) t)) ↔
      (∀ x, 0 < P.w x → ∀ e ∈ A.edges, 0 < M e x) ∧
      (∀ x, 0 < P.w x → ∀ S ∈ A.scopes, 0 < H S x) ∧ val A P M H ≤ r := by
  rw [tangent_iff (nn ht hh)]
  constructor
  · rintro ⟨hp,hs⟩
    have hm := fun x hx => ((positive h ht hh x).mp (hp x hx)).1
    have hf := fun x hx => ((positive h ht hh x).mp (hp x hx)).2
    exact ⟨hm,hf,by rw [val_eq hz hm hf]; linarith⟩
  · rintro ⟨hm,hf,hr⟩
    rw [val_eq hz hm hf] at hr
    exact ⟨fun x hx => (positive h ht hh x).mpr ⟨hm x hx,hf x hx⟩,by linarith⟩

end Bundle
end R3.Opt

end

/-! Compactness for joint choices of the law, the templates and the fields.
The upper tangent at exp(t) permits zero entries in the templates. -/
noncomputable section
open scoped Classical
open Finset Filter Topology
namespace R3.Opt

variable {α β X : Type} [Fintype α] [Fintype β] [TopologicalSpace X]
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

local instance probTopo {α : Type} [Fintype α] : TopologicalSpace (Prob α) :=
  TopologicalSpace.induced Prob.w inferInstance

private lemma closed_all {ι : Sort*} {D : ι → X → Prop}
    (h : ∀ i, IsClosed {x | D i x}) : IsClosed {x | ∀ i, D i x} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

private lemma pc : IsCompact (Set.univ : Set (Prob α)) := by
  rw [(Topology.IsInducing.induced (Prob.w (α:=α))).isCompact_iff,Set.image_univ]
  have he : Set.range (Prob.w (α:=α)) =
      Set.Icc (0 : α → ℝ) 1 ∩ {v | ∑ x, v x = 1} := by
    ext v
    constructor
    · rintro ⟨P,rfl⟩
      exact ⟨⟨P.nn,P.w_le_one⟩,P.total⟩
    · rintro ⟨⟨hn,_⟩,ht⟩
      exact ⟨⟨v,hn,ht⟩,rfl⟩
  rw [he]
  exact isCompact_Icc.inter_right
    (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)

private lemma cw {P : X → Prob α} (h : Continuous P) (a : α) :
    Continuous (fun x => (P x).w a) :=
  (continuous_apply a).comp (continuous_induced_dom.comp h)

private lemma cpush {P : X → Prob α} (h : Continuous P) (f : α → β) :
    Continuous (fun x => (P x).map f) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro y
  change Continuous (fun x => ∑ a, if f a = y then (P x).w a else 0)
  refine continuous_finsetSum _ (fun a _ => ?_)
  by_cases he : f a = y
  · simp only [he,ite_true]
    exact cw h a
  · simp only [he,ite_false]
    exact continuous_const

private lemma ckl {P : X → Prob α} (h : Continuous P) (Q : Prob α) :
    Continuous (fun x => KL (P x) Q) := by
  unfold KL Prob.avg
  refine continuous_finsetSum _ (fun a _ => ?_)
  by_cases hq : Q.w a = 0
  · simp only [hq,div_zero,Real.log_zero,mul_zero]
    exact continuous_const
  have he (v : ℝ) : v * Real.log (v / Q.w a) =
      v * Real.log v - v * Real.log (Q.w a) := by
    by_cases hz : v = 0
    · simp [hz]
    rw [Real.log_div hz hq,mul_sub]
  simp_rw [he]
  exact (Real.continuous_mul_log.comp (cw h a)).sub ((cw h a).mul continuous_const)

private lemma ctv {P : X → Prob (I → V)} (h : Continuous P)
    (Q : Prob (I → V)) (e : Finset I) :
    Continuous (fun x => tv (P x) Q e) :=
  continuous_finsetSum _ fun z _ =>
    ((cw (cpush h (fun x (i : ↥e) => x i)) z).sub continuous_const).abs

omit [Fintype α] in
private lemma contAt_sum {a : X} {f : α → X → ℝ} (s : Finset α)
    (h : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) a := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (continuousAt_const (x:=a) (y:=(0:ℝ)))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma closed_price (π : I → Prob V) (e : Finset I) (c : ℝ) (b : I → ℝ)
    {M : X → (I → V) → ℝ} (hm : ∀ y, Continuous (fun x => M x y)) :
    IsClosed {x | Price π e c b (M x)} := by
  apply isClosed_iff_frequently.mpr
  intro x hx P hp hpos
  have hc : ContinuousAt (fun y => c * P.avg (fun z => Real.log (M y z))) x := by
    refine ContinuousAt.mul (f := fun _ => c)
      (g := fun y => P.avg (fun z => Real.log (M y z))) continuousAt_const ?_
    exact contAt_sum (f := fun z y => P.w z * Real.log (M y z)) univ (fun z _ => by
      rcases (P.nn z).eq_or_lt with h0|hz
      · simp only [← h0,zero_mul]
        exact continuousAt_const
      · exact continuousAt_const.mul ((hm z).continuousAt.log (hpos z hz).ne'))
  have ht : ∀ᶠ y in 𝓝 x, ∀ z, 0 < P.w z → 0 < M y z := by
    rw [eventually_all]
    intro z
    by_cases hz : 0 < P.w z
    · filter_upwards [continuousAt_const.eventually_lt (hm z).continuousAt (hpos z hz)]
        with y hy
      exact fun _ => hy
    · exact Eventually.of_forall fun _ h => (hz h).elim
  by_contra! he
  obtain ⟨y,hy,hyp,hbad⟩ := (hx.and_eventually
    (ht.and (continuousAt_const.eventually_lt hc he))).exists
  exact not_lt_of_ge (hy P hp hyp) hbad

omit [Fintype I] [DecidableEq I] [Fintype V] in
private lemma closed_dep {M : X → (I → V) → ℝ} (S : Finset I)
    (hm : ∀ y, Continuous (fun x => M x y)) :
    IsClosed {x | Depends S (M x)} := by
  unfold Depends
  refine closed_all (fun i => closed_all (fun j => closed_all (fun _ => ?_)))
  exact isClosed_eq (hm i) (hm j)

private lemma closed_template (A : OptProblem I V) {M : X → Fac I V}
    (hm : ∀ e y, Continuous (fun x => M x e y)) :
    IsClosed {x | A.template (M x)} := by
  unfold OptProblem.template
  refine closed_all fun e => closed_all fun _ => ?_
  have ht : IsClosed {x | ∀ y, 0 ≤ M x e y ∧ M x e y ≤ Real.exp (A.L e)} :=
    closed_all fun y => IsClosed.inter (isClosed_le continuous_const (hm e y))
      (isClosed_le (hm e y) continuous_const)
  exact IsClosed.inter (closed_dep e (hm e))
    (IsClosed.inter ht (closed_price A.π e (A.c e) A.b (hm e)))

private lemma closed_field (A : OptProblem I V) {H : X → Fac I V}
    (hh : ∀ e y, Continuous (fun x => H x e y)) :
    IsClosed {x | A.field (H x)} := by
  unfold OptProblem.field Mask
  refine closed_all fun e => closed_all fun _ => ?_
  exact IsClosed.inter (closed_dep e (hh e)) (closed_all fun y => IsClosed.inter
    (isClosed_le continuous_const (hh e y)) (isClosed_le (hh e y) continuous_const))


namespace Bundle

private lemma cnorm (A : OptProblem I V) {H : X → Fac I V}
    (hh : ∀ e y, Continuous (fun x => H x e y)) :
    Continuous (fun x => A.norm (H x)) := by
  unfold OptProblem.norm Prob.avg mulF
  exact continuous_finsetSum _ fun y _ => continuous_const.mul
    (continuous_finsetProd _ fun e _ => hh e y)

private lemma cbase {A : OptProblem I V} {θ : ℝ} (hθ : 0 < θ)
    {P : X → Prob (I → V)} {H : X → Fac I V}
    (hp : Continuous P) (hh : ∀ e y, Continuous (fun x => H x e y)) :
    Continuous (fun x => base A θ (P x) (H x)) := by
  have hn := (continuous_const.max (cnorm A hh)).log (fun _ =>
    (hθ.trans_le (le_max_left _ _)).ne')
  unfold base OptProblem.D₀ OptProblem.penalty
  exact (((ckl hp A.prior).add (continuous_const.mul hn)).sub
    (continuous_finsetSum _ fun i _ => continuous_const.mul
      (ckl (cpush hp (fun x => x i)) (A.π i)))).add
        (continuous_const.mul (continuous_finsetSum _ fun e _ => ctv hp (A.T e) e))

private lemma cweight {A : OptProblem I V} (ha : A.Good) {H M : X → Fac I V}
    (hm : ∀ e y, Continuous (fun x => M x e y))
    (hh : ∀ e y, Continuous (fun x => H x e y)) (y : I → V) :
    Continuous (fun x => weight A (M x) (H x) y) := by
  have hf : Continuous (fun x => mulF (H x) A.scopes y) :=
    continuous_finsetProd _ fun e _ => hh e y
  exact (hf.rpow_const (fun _ => Or.inr (by linarith [ha.beta.2]))).mul
    (continuous_finsetProd _ fun e _ =>
      (hm e y).rpow_const (fun _ => Or.inr (ha.c_pos _).le))

private lemma ctangent {A : OptProblem I V} (ha : A.Good) {H M : X → Fac I V}
    {P : X → Prob (I → V)} (hp : Continuous P)
    (hm : ∀ e y, Continuous (fun x => M x e y))
    (hh : ∀ e y, Continuous (fun x => H x e y)) (t : (I → V) → ℝ) :
    Continuous (fun x => (P x).avg (tangent (weight A (M x) (H x)) t)) := by
  unfold Prob.avg tangent
  exact continuous_finsetSum _ fun y _ => (cw hp y).mul
    ((continuous_const.add ((cweight ha hm hh y).mul continuous_const)).sub continuous_const)

private abbrev Vars (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] :=
  Prob (I → V) × Fac I V × Fac I V × ℝ

private def cube (A : OptProblem I V) (b : ℝ) : Set (Vars I V) :=
  Set.univ ×ˢ Set.Icc 0 (fun e _ => Real.exp (max (A.L e) 0)) ×ˢ
    Set.Icc 0 1 ×ˢ Set.Icc (-A.maxCharge) b

private def admiss (A : OptProblem I V) (θ : ℝ) (x : Vars I V) : Prop :=
  x.1.ac A.prior ∧
  (∀ y, ¬ A.hard y → x.1.w y = 0) ∧
  A.template x.2.1 ∧ A.field x.2.2.1 ∧ θ ≤ A.norm x.2.2.1 ∧
  ∀ t, base A θ x.1 x.2.2.1 - x.2.2.2 ≤ x.1.avg (tangent (weight A x.2.1 x.2.2.1) t)

private lemma compact_bundle {A : OptProblem I V} (ha : A.Good) {θ : ℝ} (hθ : 0 < θ)
    (b : ℝ) : IsCompact (cube A b ∩ {x | admiss A θ x}) := by
  have hpc : IsCompact (cube A b) :=
    pc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  apply hpc.inter_right
  have hp : Continuous (fun x : Vars I V => x.1) := continuous_fst
  have hr : Continuous (fun x : Vars I V => x.2.2.2) := by fun_prop
  have hm (e : Finset I) (y : I → V) : Continuous (fun x : Vars I V => x.2.1 e y) := by
    fun_prop
  have hh (e : Finset I) (y : I → V) : Continuous (fun x : Vars I V => x.2.2.1 e y) := by
    fun_prop
  have hc : IsClosed {x : Vars I V | x.1.ac A.prior} := by
    unfold Prob.ac
    exact closed_all fun y => closed_all fun _ => isClosed_eq (cw hp y) continuous_const
  have hk : IsClosed {x : Vars I V | ∀ y, ¬ A.hard y → x.1.w y = 0} :=
    closed_all fun y => closed_all fun _ => isClosed_eq (cw hp y) continuous_const
  have hz : IsClosed {x : Vars I V | θ ≤ A.norm x.2.2.1} :=
    isClosed_le continuous_const (cnorm A hh)
  have hu : IsClosed {x : Vars I V | ∀ t, base A θ x.1 x.2.2.1 - x.2.2.2 ≤
      x.1.avg (tangent (weight A x.2.1 x.2.2.1) t)} :=
    closed_all fun t => isClosed_le ((cbase hθ hp hh).sub hr) (ctangent ha hp hm hh t)
  exact hc.inter (hk.inter ((closed_template A hm).inter
    ((closed_field A hh).inter (hz.inter hu))))


private def cut (S : Finset (Finset I)) (Y : Fac I V) : Fac I V :=
  fun s => if s ∈ S then Y s else 0

private lemma restrict_trial {A : OptProblem I V} (T : OptTrial A) {H : Fac I V}
    (hh : A.admissible T.Q H) :
    ∃ (U : OptTrial A) (K : Fac I V), A.admissible U.Q K ∧
      U.M ∈ Set.Icc 0 (fun e _ => Real.exp (max (A.L e) 0)) ∧ K ∈ Set.Icc 0 1 ∧
      val A T.Q T.M H = val A U.Q U.M K := by
  let M := cut A.edges T.M
  let K := cut A.scopes H
  have hm (e) (he : e ∈ A.edges) : M e = T.M e := ite_eq_left he
  have hk (s) (hs : s ∈ A.scopes) : K s = H s := ite_eq_left hs
  have ht : A.template M := by
    intro e he
    rw [hm e he]
    exact T.price e he
  have hp : ∀ x, 0 < T.Q.w x → ∀ e ∈ A.edges, 0 < M e x := by
    intro x hx e he
    rw [hm e he]
    exact T.pos x hx e he
  let U : OptTrial A := ⟨T.Q,M,T.ac,T.hard,ht,hp⟩
  have hn : A.norm K = A.norm H := congrArg A.prior.avg (funext fun x =>
    prod_congr rfl fun s hs => congrFun (hk s hs) x)
  have hd : A.logH K = A.logH H :=
    funext fun x => sum_congr rfl fun s hs => by rw [hk s hs]
  have hch : A.charge M = A.charge T.M :=
    funext fun x => sum_congr rfl fun e he => by rw [hm e he]
  refine ⟨U,K,⟨?_,by rw [hn]; exact hh.2.1,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro s hs
    rw [hk s hs]
    exact hh.1 s hs
  · intro x hx s hs
    rw [hk s hs]
    exact hh.2.2 x hx s hs
  · intro e x
    by_cases he : e ∈ A.edges
    · exact ((ht e he).2.1 x).1
    · exact le_of_eq (congrFun (ite_eq_right he : M e = 0) x).symm
  · intro e x
    by_cases he : e ∈ A.edges
    · exact ((ht e he).2.1 x).2.trans (Real.exp_le_exp.mpr (le_max_left _ _))
    · change M e x ≤ _
      rw [show M e = 0 from ite_eq_right he]
      exact (Real.exp_pos _).le
  · intro e x
    by_cases he : e ∈ A.scopes
    · rw [hk e he]
      exact ((hh.1 e he).2 x).1
    · exact le_of_eq (congrFun (ite_eq_right he : K e = 0) x).symm
  · intro e x
    by_cases he : e ∈ A.scopes
    · rw [hk e he]
      exact ((hh.1 e he).2 x).2
    · rw [show K e = 0 from ite_eq_right he]
      exact zero_le_one
  · simp only [U,val,OptProblem.valueAt,OptProblem.score,hn,hd,hch]

private lemma baseline {A : OptProblem I V} (h : A.Good) : Nonempty (OptTrial A) := by
  obtain ⟨x,hx,hy⟩ := h.feasible
  let P : Prob (I → V) := {
    w := fun y => if y = x then 1 else 0
    nn y := by split <;> norm_num
    total := by simp
  }
  have he (y) (hz : 0 < P.w y) : y = x := by
    by_contra hn
    simp [P,hn] at hz
  exact ⟨⟨P,fun _ _ => 1,ac_iff.mpr (fun y hz => (he y hz).symm ▸ hx),
    fun y hz => (he y hz).symm ▸ hy,OptProblem.one_template h,
    fun _ _ _ _ => zero_lt_one⟩⟩

private lemma cost_norm {A : OptProblem I V} (h : A.Good) (T : OptTrial A) {H : Fac I V}
    (hh : A.admissible T.Q H) {b : ℝ} (hb : val A T.Q T.M H ≤ b) :
    -A.maxCharge ≤ val A T.Q T.M H ∧
    Real.exp (-((b+A.maxCharge)/((1-A.β)*A.η))) ≤ A.norm H := by
  have he := OptProblem.value_lower h T hh
  change _ ≤ val A T.Q T.M H at he
  have hp : 0 < (1-A.β)*A.η := mul_pos (by linarith [h.beta.2]) h.eta.1
  have hz := Real.log_nonpos hh.2.1.le
    (show A.norm H ≤ 1 from A.prior.avg_le fun x => (OptProblem.weight_mask hh.1 x).2)
  constructor
  · linarith [mul_nonneg hp.le (neg_nonneg.mpr hz)]
  rw [← Real.le_log_iff_exp_le hh.2.1, neg_le, le_div_iff₀ hp]
  linarith

private lemma joint_min {A : OptProblem I V} (h : A.Good) :
    ∃ (T : OptTrial A) (H : Fac I V), A.admissible T.Q H ∧
      ∀ (U : OptTrial A) (K : Fac I V), A.admissible U.Q K →
        val A T.Q T.M H ≤ val A U.Q U.M K := by
  obtain ⟨T₀⟩ := baseline h
  let b := val A T₀.Q T₀.M (fun _ _ => 1)
  let θ := Real.exp (-((b+A.maxCharge)/((1-A.β)*A.η)))
  let S := cube A b ∩ {x | admiss A θ x}
  have hθ : 0 < θ := Real.exp_pos _
  have hc : IsCompact S := compact_bundle h hθ b
  have hinc (T : OptTrial A) (H : Fac I V) (hh : A.admissible T.Q H)
      (hb : val A T.Q T.M H ≤ b) :
      ∃ x ∈ S, x.2.2.2 = val A T.Q T.M H := by
    obtain ⟨U,K,hk,hm,hK,he⟩ := restrict_trial T hh
    rw [he] at hb ⊢
    obtain ⟨hl,hz⟩ := cost_norm h U hk hb
    refine ⟨(U.Q,U.M,K,val A U.Q U.M K),
      ⟨⟨Set.mem_univ _,hm,hK,hl,hb⟩,U.ac,?_,U.price,hk.1,hz,?_⟩,rfl⟩
    · intro y hy
      exact le_antisymm (le_of_not_gt fun hu => hy (U.hard y hu)) (U.Q.nn y)
    · exact (lower h U.price hk.1 hz _).mpr ⟨U.pos,hk.2.2,le_rfl⟩
  obtain ⟨a,ha,-⟩ := hinc T₀ _ (A.one_adm T₀.Q) le_rfl
  obtain ⟨⟨Q,M,H,r⟩,hx,hmin⟩ := hc.exists_isMinOn ⟨a,ha⟩
    (f:=fun x => x.2.2.2) (by fun_prop)
  obtain ⟨hq,hk,ht,hf,hz,he⟩ := hx.2
  obtain ⟨hp,hH,hr⟩ := (lower h ht hf hz r).mp he
  let T : OptTrial A := ⟨Q,M,hq,fun y hy => Classical.byContradiction fun hn => hy.ne' (hk y hn),ht,hp⟩
  refine ⟨T,H,⟨hf,hθ.trans_le hz,hH⟩,?_⟩
  intro U K hk'
  by_cases hU : val A U.Q U.M K ≤ b
  · obtain ⟨x,hx',ht'⟩ := hinc U K hk' hU
    exact hr.trans ((hmin hx').trans_eq ht')
  · exact hr.trans (hx.1.2.2.2.2.trans (le_of_not_ge hU))

end Bundle
end R3.Opt

namespace R3
open Opt.Bundle
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

private theorem trial_greatest {A : OptProblem I V} (h : A.Good) (T : OptTrial A)
    {r : ℝ} (hmin : ∀ H, A.admissible T.Q H → r ≤ val A T.Q T.M H) :
    r ≤ A.energy T.Q T.M + A.penalty T.Q := by
  let b := (A.D₀ T.Q - (∑ i, (A.β-A.α i)*KL (T.Q.marg i) (A.π i)) -
    T.Q.avg (A.charge T.M) + A.penalty T.Q - r)/(1-A.β)
  have hp : 0 < 1-A.β := by linarith [h.beta.2]
  have hs : A.G₀ T.Q ≤ b := by
    refine csSup_le ⟨_,_,A.one_adm T.Q,rfl⟩ ?_
    rintro _ ⟨H,hh,rfl⟩
    unfold b
    rw [le_div_iff₀ hp]
    have h₁ := hmin H hh
    unfold Opt.Bundle.val OptProblem.valueAt at h₁
    linarith
  unfold b at hs
  rw [le_div_iff₀ hp] at hs
  unfold OptProblem.energy OptProblem.valueAt
  linarith

theorem optimize (A : OptProblem I V) (h : A.Good) : Nonempty (OptResult A) := by
  obtain ⟨T,H,ha,hmin⟩ := joint_min h
  have hall (U : OptTrial A) : val A T.Q T.M H ≤ A.energy U.Q U.M + A.penalty U.Q :=
    trial_greatest h U (hmin U)
  have hl := A.energy_le h T.ac ha T.M
  have he : A.G₀ T.Q = A.score T.Q H := by
    apply le_antisymm _ (OptProblem.score_le_G₀ h T.ac ha)
    have hp : 0 < 1-A.β := by linarith [h.beta.2]
    apply le_of_mul_le_mul_left _ hp
    have hu := hall T
    unfold Opt.Bundle.val OptProblem.energy OptProblem.valueAt at hu
    linarith
  exact ⟨⟨T,h,H,ha,he,fun U => (add_le_add_left hl _).trans (hall U)⟩⟩

end R3

end

/-! Quantitative contract for optimal blocks. -/
noncomputable section
open scoped Classical
open Finset Filter
namespace R3
open Params

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] {A : OptProblem I V}

structure OptScaled (p k : ℕ) (Z : OptResult A) : Prop where
  sz : A.t = t p
  be : A.β = beta p
  gap : A.g = Params.gap p
  eta : A.η = Params.eta p
  ref : A.γ = Params.refresh p
  penalty : A.ω ≤ omegaPrice p
  lo : ∀ i, alphaTwo p k ≤ A.α i
  hi : ∀ i, A.α i ≤ alphaPacket p
  old : ∀ e ∈ pairs A.old, A.L e = oldCap p
  arm : ∀ i ∈ A.old, ∀ y ∈ A.future, A.L {i,y} ≤ mixedCap p
  cost : Z.E ≤ energy p k

def optPrec (p : ℕ) (A : OptProblem I V) : ℝ :=
  if A.ω = 0 then (sc p 170)⁻¹ else (sc p 90)⁻¹

def OptProblem.deficit (A : OptProblem I V) (i : I) : ℝ := (A.α i + A.η) / A.β

def OptResult.capEvent (Z : OptResult A) (C : ℝ) (x : I → V) : Prop :=
  A.g * (∑ e ∈ pairs A.old, max 0 (Real.log (Z.K e x))) ≤ C ∧
    ∀ i ∈ A.old, ∀ y ∈ A.future,
      Real.log (Z.K {i,y} x) ≤ A.L {i,y} + C ∧
      Real.log (kernel Z.Q {i,y} x) ≤ A.L {i,y} + C

structure OptTests (p k : ℕ) (Z : OptResult A) (ν : I → Prob V) : Prop where
  ku : ∀ e ∈ A.edges, KU ν Z.K e (1 + delta p) (sharp p)
  fu : ∀ f ∈ A.faces, FU ν Z.K (Z.F (energy p k)) f (1 + delta p) (middle p) (sharp p)
  pairMean : ∀ e ∈ A.edges, (Prob.pi ν).avg (Z.K e) = 1
  faceMean : ∀ f ∈ A.faces, 1 - delta p ≤ (Prob.pi ν).avg
    (fun x => kg Z.K f x * Z.F (energy p k) f x)

structure OptEstimates (p k : ℕ) (Z : OptResult A) : Prop where
  lower : -1 ≤ Z.E
  nu_dom : ∀ i, (Z.ν i).dom (sc p 700 / A.α i) (A.π i)
  q_dom : ∀ i, (Z.Q.marg i).dom (sc p 700 / A.α i) (A.π i)
  bounded : BoundedFac Z.K A.edges (cap p)
  boundedF : BoundedFac (Z.F (energy p k)) A.faces (faceCap p k)
  rawPower : ∀ e ∈ A.edges, PairPower Z.Q e A.deficit (1 + optPrec p A)
  kernelPower : ∀ e ∈ A.edges, RectPower Z.ν Z.K e A.deficit (1 + optPrec p A)
  tests : OptTests p k Z Z.ν
  shifted : ∀ (i : I) (L : ℝ), 0 ≤ L → A.α i * L ≤ 1 / vbase p ^ 2 →
    ∃ S : V → Prop, 1 - delta p ≤ (Z.ν i).mass S ∧
      ∀ ξ : Prob V, ξ.dom L (Z.ν i) → (∀ x, 0 < ξ.w x → S x) →
      OptTests p k Z (Function.update Z.ν i ξ)
  shiftKU : ∀ (i : I) (L : ℝ), 0 ≤ L → A.α i * L ≤ 1 / vbase p ^ 2 →
    ∀ ξ : Prob V, ξ.dom L (Z.ν i) → ∀ e ∈ A.edges,
      KU (Function.update Z.ν i ξ) Z.K e (1 + optPrec p A) (sharp p)
  gcomp : |Z.G₀ - Z.Q.avg (fun x => Real.log (Z.Γ univ x / A.prior.w x))| ≤ optPrec p A
  lowerprice : Z.R + ∑ e ∈ A.edges, Z.Q.avg (Z.d e) ≤ Z.E + optPrec p A
  lowerold : Z.R + A.g * (∑ e ∈ pairs A.old,
    Z.Q.avg (fun x => max 0 (Real.log (Z.K e x)))) ≤
      Z.E + 2 * (A.t:ℝ)^2 * A.g + optPrec p A
  upperMask : ∀ h : (I → V) → ℝ, Mask h →
    Z.W.avg h ≤ (1 + optPrec p A) * (Prob.pi Z.ν).avg
      (fun x => mulF Z.K A.edges x * h x) + Real.exp (-sc p 720)
  lowerMask : ∀ h : (I → V) → ℝ, Mask h →
    (Prob.pi Z.ν).avg (fun x => mulF Z.K A.edges x * h x) ≤
      (1 + optPrec p A) * Z.W.avg h + Real.exp (-sc p 720)
  inputcaps : Z.Q.mass (fun x => ¬ Z.capEvent (sc p 165) x) ≤ ((sc p 164)⁻¹)^2

def OptAt (p : ℕ) : Prop :=
  ∀ (I V : Type) [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (k : ℕ), 1 ≤ k → k ≤ p → ∀ (A : OptProblem I V) (Z : OptResult A),
      OptScaled p k Z → OptEstimates p k Z

end R3

end
