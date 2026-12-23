import Conjectures.ChromaticTrees.FiveBranchingReconstruction.Part04

/- Zero -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Spray
open Lens

variable (μ : ℕ → R) (t : R)


variable {μ} {d e : Five}

lemma coil_zero {s : R[X]} (a : center μ s = s) (k : ℕ) :
    coil μ 0 s k = s := by
  induction k with
  | zero => rfl
  | succ k h => simp only [coil,V,map_zero,zero_mul,add_zero,one_mul,h,a]

lemma fan_zero (h1 : μ 1 = 0) (L : Multiset ℕ) :
    (L.map (fun i => coil μ 0 X (i-1))).prod = X^L.card := by
  have a : center μ X = X := by rw [center,mom_X,h1,map_zero,sub_zero]
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i l ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,coil_zero a,ih,Multiset.card_cons,pow_succ']

lemma probe_zero (h0 : μ 0 = 1) (h1 : μ 1 = 0) (a : Shape) :
    probe μ 0 a = plainShape μ a := by
  induction a with
  | fan L => simp only [probe,plainShape,V,map_zero,zero_mul,add_zero,one_mul,fan_zero h1]
  | link a b k i j => rw [probe,i,j,coil_zero (center_idem h0 _),plainShape]

def skeletal (μ : ℕ → R) (a : Shape) : R := mom μ (plainShape μ a)

theorem skeleton (h0 : μ 0 = 1) (h1 : μ 1 = 0)
    (p : Five.Pairing G H d e) :
    skeletal μ d.tree = skeletal μ e.tree := by
  have h := measure 0 h0 h1 p
  rwa [probe_zero h0 h1,probe_zero h0 h1] at h

end Spray
end LeafSplit
end

/- Expose -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray

variable (μ : ℕ → R)

/-- Close the component of a root with i extra marks. -/
def atRoot (i : ℕ) (a : R[X]) := mom μ (a * X^i)

lemma at_zero (a : R[X]) : atRoot μ 0 a = mom μ a := by
  simp [atRoot]

lemma at_pow (i j : ℕ) : atRoot μ i (X^j) = μ (j+i) := by
  rw [atRoot,← pow_add,mom_pow]

lemma at_link (i : ℕ) (a b : R[X]) :
    atRoot μ i (a * center μ b) =
    atRoot μ i (a*b) - atRoot μ i a * atRoot μ 0 b := by
  rw [at_zero,atRoot,atRoot,atRoot,center,mul_sub,sub_mul,map_sub,
    mul_comm a (C _),mul_assoc (C _),mom_mul,mul_comm _ (mom μ b)]

lemma at_shift (i j : ℕ) (a : R[X]) :
    atRoot μ i (a * X^j) = atRoot μ (j+i) a := by
  rw [atRoot,atRoot,mul_assoc,pow_add]

lemma at_pair (i : ℕ) (a b c : R[X]) :
    atRoot μ i (a*(b * center μ c)) =
    atRoot μ i (a*b*c) - atRoot μ i (a*b) * atRoot μ 0 c := by
  rw [← mul_assoc,at_link]

/-- Arm counts at the five branching vertices, with their incidence type. -/
structure Counts where
  kind : Lens.Topology
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def load (p : Five) : Counts :=
  ⟨p.kind,p.A.card,p.B.card,p.C.card,p.D.card,p.E.card⟩

namespace Counts

def raw (q : Counts) : Multiset ℕ :=
  q.a ::ₘ q.b ::ₘ q.c ::ₘ q.d ::ₘ q.e ::ₘ 0

def degrees (q : Counts) : Multiset ℕ :=
  match q.kind with
  | .path => (q.a-1) ::ₘ q.b ::ₘ q.c ::ₘ q.d ::ₘ (q.e-1) ::ₘ 0
  | .fork => (q.a-1) ::ₘ q.b ::ₘ (q.c+1) ::ₘ (q.d-1) ::ₘ (q.e-1) ::ₘ 0
  | .star => (q.a-1) ::ₘ (q.b-1) ::ₘ (q.c+2) ::ₘ (q.d-1) ::ₘ (q.e-1) ::ₘ 0

def Valid (q : Counts) : Prop :=
  2 ≤ q.a ∧ 2 ≤ q.e ∧
    match q.kind with
    | .path => 1 ≤ q.b ∧ 1 ≤ q.c ∧ 1 ≤ q.d
    | .fork => 1 ≤ q.b ∧ 2 ≤ q.d
    | .star => 2 ≤ q.b ∧ 2 ≤ q.d

end Counts

lemma degrees (p : Five) : (load p).degrees = p.tree.weights := by
  unfold load Counts.degrees Five.tree
  cases p.kind <;> simp [Shape.weights, Shape.inner, Shape.width,← Multiset.cons_zero,
      Multiset.cons_swap]

lemma valid {p : Five} (h : Five.Seen G p) : (load p).Valid := by
  obtain ⟨_,f⟩ := h.1
  have t := positive_weights f h.2
  rw [← degrees] at t
  unfold Counts.Valid load
  unfold load Counts.degrees at t
  cases hk : p.kind <;> simp [hk, Multiset.forall_mem_cons] at t ⊢ <;> omega

end Bough
end LeafSplit
end

/- Grading -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


abbrev Block := Multiset ℕ
abbrev Bag := Multiset Block
abbrev Scores := AddMonoidAlgebra ℤ Block

def tag (u : Block) : Scores := .single u 1
def traceBag (l : Bag) : Scores := (l.map tag).sum
def mark (i : ℕ) : Scores := if i = 0 then 1 else if i = 1 then 0 else tag {i}

lemma tag_mul (u v : Block) : tag u * tag v = tag (u+v) := by
  simp [tag,AddMonoidAlgebra.single_mul_single]

lemma mark_good {i : ℕ} (h : 2 ≤ i) : mark i = tag {i} :=
  by simp [mark, show i ≠ 0 by omega, show i ≠ 1 by omega]

lemma mark_zero : mark 0 = 1 := by simp [mark]
lemma mark_one : mark 1 = 0 := by simp [mark]

lemma trace_nil : traceBag 0 = 0 := by simp [traceBag]
lemma trace_cons (u : Block) (l : Bag) : traceBag (u ::ₘ l) = tag u + traceBag l := by
  simp [traceBag]

lemma observe (m : Block) (l : Bag) : (traceBag l).coeff m = l.count m := by
  induction l using Multiset.induction_on with
  | empty => simp [trace_nil]
  | cons u l ih =>
    rw [trace_cons,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih]
    by_cases h : u = m
    · subst u; simp [tag,add_comm]
    · simp [tag,h,Ne.symm h]

def Homogeneous (l : Bag) (s : ℕ) : Prop := ∀ u ∈ l, u.card = s

lemma graded {l : Bag} {s : ℕ} (h : Homogeneous l s) (m : Block) :
    (traceBag l).coeff m = if m.card = s then (l.count m : ℤ) else 0 := by
  rw [observe]
  split
  · rfl
  · next ne =>
    have k : m ∉ l := fun a => ne (h m a)
    simp [k]

structure Ledger where
  g1 : Bag
  g2 : Bag
  g3 : Bag
  g4 : Bag
  g5 : Bag

def Ledger.Nice (t : Ledger) : Prop :=
  Homogeneous t.g1 1 ∧ Homogeneous t.g2 2 ∧ Homogeneous t.g3 3 ∧
    Homogeneous t.g4 4 ∧ Homogeneous t.g5 5

def Ledger.read (t : Ledger) : Scores :=
  traceBag t.g1 - traceBag t.g2 + traceBag t.g3 - traceBag t.g4 + traceBag t.g5

lemma Ledger.entry {t : Ledger} (f : t.Nice) (m : Block) :
    t.read.coeff m =
      (if m.card = 1 then (t.g1.count m : ℤ) else 0)
      - (if m.card = 2 then (t.g2.count m : ℤ) else 0)
      + (if m.card = 3 then (t.g3.count m : ℤ) else 0)
      - (if m.card = 4 then (t.g4.count m : ℤ) else 0)
      + (if m.card = 5 then (t.g5.count m : ℤ) else 0) := by
  rcases f with ⟨a,b,c,d,e⟩
  simp only [Ledger.read, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub,
    Finsupp.add_apply, Finsupp.sub_apply, graded a, graded b, graded c, graded d, graded e]

lemma unique {l r : Bag} {s : ℕ} (a : Homogeneous l s) (b : Homogeneous r s)
    (h : ∀ m : Block, m.card = s → l.count m = r.count m) : l = r := by
  apply Multiset.ext.mpr
  intro m
  by_cases e : m.card = s
  · exact h m e
  have h1 : m ∉ l := fun i => e (a m i)
  have h2 : m ∉ r := fun i => e (b m i)
  simp [h1,h2]

lemma Ledger.identify {t u : Ledger} (a : t.Nice) (b : u.Nice)
    (h : t.read = u.read) : t = u := by
  have f (m : Block) := congrArg (fun z : Scores => z.coeff m) h
  have q (m : Block) := (Ledger.entry a m).symm.trans ((f m).trans (Ledger.entry b m))
  obtain ⟨a1,a2,a3,a4,a5⟩ := a
  obtain ⟨b1,b2,b3,b4,b5⟩ := b
  have e1 := unique a1 b1 fun m hm => by simpa [hm] using q m
  have e2 := unique a2 b2 fun m hm => by simpa [hm] using q m
  have e3 := unique a3 b3 fun m hm => by simpa [hm] using q m
  have e4 := unique a4 b4 fun m hm => by simpa [hm] using q m
  have e5 := unique a5 b5 fun m hm => by simpa [hm] using q m
  cases t; cases u
  rw [Ledger.mk.injEq]
  exact ⟨e1,e2,e3,e4,e5⟩

end Bough
end LeafSplit
end

/- Encoding -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


def eraseOne (l : Bag) : Bag := l.filter (fun m => 1 ∉ m)
def encoded (μ : ℕ → R) (l : Bag) : R := (l.map (fun m => (m.map μ).prod)).sum

lemma tag_nil : tag 0 = 1 := by
  exact (AddMonoidAlgebra.one_def).symm

lemma mark_eval {b : Block} (h : 0 ∉ b) :
    (b.map mark).prod = if 1 ∈ b then 0 else tag b := by
  induction b using Multiset.induction_on with
  | empty => simp [tag_nil]
  | cons i t ih =>
    simp only [Multiset.mem_cons, not_or] at h
    rw [Multiset.map_cons,Multiset.prod_cons,ih h.2]
    by_cases hi : i = 1
    · simp [hi,mark_one]
    by_cases ht : 1 ∈ t
    · simp [ht]
    rw [mark_good (show 2 ≤ i by omega)]
    simp [ht,Ne.symm hi,tag_mul]

def SafeBag (l : Bag) : Prop := ∀ b ∈ l, 0 ∉ b

lemma trace_encode {l : Bag} (s : SafeBag l) :
    traceBag (eraseOne l) = encoded mark l := by
  unfold eraseOne encoded
  induction l using Multiset.induction_on with
  | empty => simp [trace_nil]
  | cons b l ih =>
    simp only [SafeBag,Multiset.forall_mem_cons] at s
    rw [Multiset.map_cons,Multiset.sum_cons,mark_eval s.1]
    by_cases h : 1 ∈ b
    · simp [h, ih s.2]
    · simp [h, trace_cons, ih s.2]

def Ledger.keep (t : Ledger) : Ledger :=
  ⟨eraseOne t.g1, eraseOne t.g2, eraseOne t.g3, eraseOne t.g4, eraseOne t.g5⟩

def Ledger.safe (t : Ledger) : Prop :=
  SafeBag t.g1 ∧ SafeBag t.g2 ∧ SafeBag t.g3 ∧ SafeBag t.g4 ∧ SafeBag t.g5

def Ledger.eval (μ : ℕ → R) (t : Ledger) : R :=
  encoded μ t.g1 - encoded μ t.g2 + encoded μ t.g3 - encoded μ t.g4 + encoded μ t.g5

lemma Ledger.keep_nice {t : Ledger} (h : t.Nice) : t.keep.Nice := by
  have step {l : Bag} {n : ℕ} (x : Homogeneous l n) : Homogeneous (eraseOne l) n :=
    fun a ha => x a (Multiset.mem_filter.mp ha).1
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨step a,step b,step c,step d,step e⟩

lemma Ledger.decode {t : Ledger} (h : t.safe) : t.keep.read = Ledger.eval mark t := by
  obtain ⟨a,b,c,d,e⟩ := h
  simp only [Ledger.keep,Ledger.read,Ledger.eval,trace_encode a,trace_encode b,
    trace_encode c,trace_encode d,trace_encode e]

end Bough
end LeafSplit
end

/- Masks -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray

variable (μ : ℕ → R)

/-- Each factor records the sum of arm counts on one component.
The five groups use zero, one, two, three and four cuts. -/
def phi (q : Counts) : R :=
  match q.kind with
  | .path => μ (q.a+q.b+q.c+q.d+q.e)
      - μ (q.a) * μ (q.b+q.c+q.d+q.e)
      - μ (q.a+q.b) * μ (q.c+q.d+q.e)
      - μ (q.a+q.b+q.c) * μ (q.d+q.e)
      - μ (q.a+q.b+q.c+q.d) * μ (q.e)
      + μ (q.a) * μ (q.b) * μ (q.c+q.d+q.e)
      + μ (q.a) * μ (q.b+q.c) * μ (q.d+q.e)
      + μ (q.a+q.b) * μ (q.c) * μ (q.d+q.e)
      + μ (q.a) * μ (q.b+q.c+q.d) * μ (q.e)
      + μ (q.a+q.b) * μ (q.c+q.d) * μ (q.e)
      + μ (q.a+q.b+q.c) * μ (q.d) * μ (q.e)
      - μ (q.a) * μ (q.b) * μ (q.c) * μ (q.d+q.e)
      - μ (q.a) * μ (q.b) * μ (q.c+q.d) * μ (q.e)
      - μ (q.a) * μ (q.b+q.c) * μ (q.d) * μ (q.e)
      - μ (q.a+q.b) * μ (q.c) * μ (q.d) * μ (q.e)
      + μ (q.a) * μ (q.b) * μ (q.c) * μ (q.d) * μ (q.e)
  | .fork => μ (q.a+q.b+q.c+q.d+q.e)
      - μ (q.a) * μ (q.b+q.c+q.d+q.e)
      - μ (q.a+q.b) * μ (q.c+q.d+q.e)
      - μ (q.a+q.b+q.c+q.e) * μ (q.d)
      - μ (q.a+q.b+q.c+q.d) * μ (q.e)
      + μ (q.a) * μ (q.b) * μ (q.c+q.d+q.e)
      + μ (q.a) * μ (q.b+q.c+q.e) * μ (q.d)
      + μ (q.a+q.b) * μ (q.c+q.e) * μ (q.d)
      + μ (q.a) * μ (q.b+q.c+q.d) * μ (q.e)
      + μ (q.a+q.b) * μ (q.c+q.d) * μ (q.e)
      + μ (q.a+q.b+q.c) * μ (q.d) * μ (q.e)
      - μ (q.a) * μ (q.b) * μ (q.c+q.e) * μ (q.d)
      - μ (q.a) * μ (q.b) * μ (q.c+q.d) * μ (q.e)
      - μ (q.a) * μ (q.b+q.c) * μ (q.d) * μ (q.e)
      - μ (q.a+q.b) * μ (q.c) * μ (q.d) * μ (q.e)
      + μ (q.a) * μ (q.b) * μ (q.c) * μ (q.d) * μ (q.e)
  | .star => μ (q.a+q.b+q.c+q.d+q.e)
      - μ (q.a) * μ (q.b+q.c+q.d+q.e)
      - μ (q.a+q.c+q.d+q.e) * μ (q.b)
      - μ (q.a+q.b+q.c+q.e) * μ (q.d)
      - μ (q.a+q.b+q.c+q.d) * μ (q.e)
      + μ (q.a) * μ (q.b) * μ (q.c+q.d+q.e)
      + μ (q.a) * μ (q.b+q.c+q.e) * μ (q.d)
      + μ (q.a+q.c+q.e) * μ (q.b) * μ (q.d)
      + μ (q.a) * μ (q.b+q.c+q.d) * μ (q.e)
      + μ (q.a+q.c+q.d) * μ (q.b) * μ (q.e)
      + μ (q.a+q.b+q.c) * μ (q.d) * μ (q.e)
      - μ (q.a) * μ (q.b) * μ (q.c+q.e) * μ (q.d)
      - μ (q.a) * μ (q.b) * μ (q.c+q.d) * μ (q.e)
      - μ (q.a) * μ (q.b+q.c) * μ (q.d) * μ (q.e)
      - μ (q.a+q.c) * μ (q.b) * μ (q.d) * μ (q.e)
      + μ (q.a) * μ (q.b) * μ (q.c) * μ (q.d) * μ (q.e)

set_option maxHeartbeats 1100000 in
theorem close (p : Five) : skeletal μ p.tree = phi μ (load p) := by
  rw [skeletal,← at_zero]
  unfold Five.tree phi load
  cases p.kind <;>
    simp only [plainShape,at_link,at_pair,at_shift,at_pow,Nat.add_zero] <;> ring_nf

theorem compare {p q : Five} (h : Five.Pairing G H p q) (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    phi μ (load p) = phi μ (load q) := by
  rw [← close,← close]
  exact skeleton h0 h1 h

end Bough
end LeafSplit
end

/- BoughSheets -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


def cutspath (a b c d e : ℕ) : Ledger :=
  ⟨((a+b+c+d+e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b+c+d+e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c+d+e) ::ₘ 0) ::ₘ
    ((a+b+c) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a+b+c+d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (c+d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (c) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ 0⟩

lemma nicepath (a b c d e : ℕ) : (cutspath a b c d e).Nice := by
  simp [Ledger.Nice, Homogeneous, cutspath]

lemma safepath {a b c d e : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    (cutspath a b c d e).safe := by
  simp [Ledger.safe, SafeBag, cutspath]; omega

lemma evalpath (μ : ℕ → R) (a b c d e : ℕ) :
    Ledger.eval μ (cutspath a b c d e) = phi μ ⟨.path, a, b, c, d, e⟩ := by
  simp only [Ledger.eval,encoded,cutspath,phi,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,Multiset.prod_cons,Multiset.prod_zero,
    mul_one,add_zero]
  ring

def cutsfork (a b c d e : ℕ) : Ledger :=
  ⟨((a+b+c+d+e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b+c+d+e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c+d+e) ::ₘ 0) ::ₘ
    ((a+b+c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b+c+d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (c+d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ 0⟩

lemma nicefork (a b c d e : ℕ) : (cutsfork a b c d e).Nice := by
  simp [Ledger.Nice, Homogeneous, cutsfork]

lemma safefork {a b c d e : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    (cutsfork a b c d e).safe := by
  simp [Ledger.safe, SafeBag, cutsfork]; omega

lemma evalfork (μ : ℕ → R) (a b c d e : ℕ) :
    Ledger.eval μ (cutsfork a b c d e) = phi μ ⟨.fork, a, b, c, d, e⟩ := by
  simp only [Ledger.eval,encoded,cutsfork,phi,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,Multiset.prod_cons,Multiset.prod_zero,
    mul_one,add_zero]
  ring

def cutsstar (a b c d e : ℕ) : Ledger :=
  ⟨((a+b+c+d+e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b+c+d+e) ::ₘ 0) ::ₘ
    ((a+c+d+e) ::ₘ (b) ::ₘ 0) ::ₘ
    ((a+b+c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b+c+d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (c+d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+c+e) ::ₘ (b) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+c+d) ::ₘ (b) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (c+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (c+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+c) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (c) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ 0⟩

lemma nicestar (a b c d e : ℕ) : (cutsstar a b c d e).Nice := by
  simp [Ledger.Nice, Homogeneous, cutsstar]

lemma safestar {a b c d e : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    (cutsstar a b c d e).safe := by
  simp [Ledger.safe, SafeBag, cutsstar]; omega

lemma evalstar (μ : ℕ → R) (a b c d e : ℕ) :
    Ledger.eval μ (cutsstar a b c d e) = phi μ ⟨.star, a, b, c, d, e⟩ := by
  simp only [Ledger.eval,encoded,cutsstar,phi,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,Multiset.prod_cons,Multiset.prod_zero,
    mul_one,add_zero]
  ring

def cutsfork0 (a b d e : ℕ) : Ledger :=
  ⟨((a+b+d+e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b+d+e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a+b+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b+d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    0⟩

lemma nicefork0 (a b d e : ℕ) : (cutsfork0 a b d e).Nice := by
  simp [Ledger.Nice, Homogeneous, cutsfork0]

lemma safefork0 {a b d e : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e) :
    (cutsfork0 a b d e).safe := by
  simp [Ledger.safe, SafeBag, cutsfork0]; omega

lemma evalfork0 (μ : ℕ → R) (hz : μ 0 = 1) (a b d e : ℕ) :
    Ledger.eval μ (cutsfork0 a b d e) = phi μ ⟨.fork, a, b, 0, d, e⟩ := by
  simp only [Ledger.eval,encoded,cutsfork0,phi,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,Multiset.prod_cons,Multiset.prod_zero,
    mul_one,add_zero,hz,Nat.zero_add]
  ring

def cutsstar0 (a b d e : ℕ) : Ledger :=
  ⟨((a+b+d+e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b+d+e) ::ₘ 0) ::ₘ
    ((a+d+e) ::ₘ (b) ::ₘ 0) ::ₘ
    ((a+b+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+b+d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (d+e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+e) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a+e) ::ₘ (b) ::ₘ (d) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b+d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+d) ::ₘ (b) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a+b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    ((a) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ
    ((a) ::ₘ (b) ::ₘ (d) ::ₘ (e) ::ₘ 0) ::ₘ 0,
    0⟩

lemma nicestar0 (a b d e : ℕ) : (cutsstar0 a b d e).Nice := by
  simp [Ledger.Nice, Homogeneous, cutsstar0]

lemma safestar0 {a b d e : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e) :
    (cutsstar0 a b d e).safe := by
  simp [Ledger.safe, SafeBag, cutsstar0]; omega

lemma evalstar0 (μ : ℕ → R) (hz : μ 0 = 1) (a b d e : ℕ) :
    Ledger.eval μ (cutsstar0 a b d e) = phi μ ⟨.star, a, b, 0, d, e⟩ := by
  simp only [Ledger.eval,encoded,cutsstar0,phi,Multiset.map_cons,Multiset.map_zero,
    Multiset.sum_cons,Multiset.sum_zero,Multiset.prod_cons,Multiset.prod_zero,
    mul_one,add_zero,hz,Nat.zero_add]
  ring

end Bough
end LeafSplit
end

/- BoughLedger -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts

def table (q : Counts) : Ledger :=
  match q.kind with
  | .path => cutspath q.a q.b q.c q.d q.e
  | .fork => if q.c = 0 then cutsfork0 q.a q.b q.d q.e else cutsfork q.a q.b q.c q.d q.e
  | .star => if q.c = 0 then cutsstar0 q.a q.b q.d q.e else cutsstar q.a q.b q.c q.d q.e

def data (q : Counts) := q.table.keep

lemma recover {q : Counts} (h : q.Valid) :
    q.data.Nice ∧ q.data.read = phi mark q := by
  obtain ⟨t,a,b,c,d,e⟩ := q
  unfold Valid at h
  rcases h with ⟨ha,he,h⟩
  unfold data table
  cases t <;> simp only at ha he h ⊢
  · exact ⟨Ledger.keep_nice (nicepath ..), (Ledger.decode (safepath (by omega)
      (by omega) (by omega) (by omega) (by omega))).trans (evalpath ..)⟩
  · split
    · next hc =>
      subst c
      exact ⟨Ledger.keep_nice (nicefork0 ..), (Ledger.decode (safefork0 (by omega)
        (by omega) (by omega) (by omega))).trans (evalfork0 mark mark_zero ..)⟩
    · exact ⟨Ledger.keep_nice (nicefork ..), (Ledger.decode (safefork (by omega)
        (by omega) (by omega) (by omega) (by omega))).trans (evalfork ..)⟩
  · split
    · next hc =>
      subst c
      exact ⟨Ledger.keep_nice (nicestar0 ..), (Ledger.decode (safestar0 (by omega)
        (by omega) (by omega) (by omega))).trans (evalstar0 mark mark_zero ..)⟩
    · exact ⟨Ledger.keep_nice (nicestar ..), (Ledger.decode (safestar (by omega)
        (by omega) (by omega) (by omega) (by omega))).trans (evalstar ..)⟩

def shifts (x : Counts) : Block := x.degrees.map Nat.succ

structure Match (x y : Counts) : Prop where
  left : x.Valid
  right : y.Valid
  wg : x.shifts = y.shifts
  cuts : x.data = y.data

lemma Match.turn {x y : Counts} (h : x.Match y) : y.Match x :=
  ⟨h.right,h.left,h.wg.symm,h.cuts.symm⟩

lemma matching {p q : Five} (h : Five.Pairing G H p q) : (load p).Match (load q) := by
  have a := valid h.left
  have b := valid h.right
  refine ⟨a,b,?_,Ledger.identify (recover a).1 (recover b).1 ?_⟩
  · rw [shifts,shifts,Bough.degrees,Bough.degrees,h.read.1.1]
  · rw [(recover a).2,(recover b).2,Bough.compare mark h mark_zero mark_one]

end Counts

end Bough
end LeafSplit
end

/- Picks -/
noncomputable section
namespace LeafSplit
open Finset SimpleGraph ForestSignature TwigTree ThreeBoughs
open Classical Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {A B D : Finset (Fin n)} {v w : Fin n}
variable {R : Type} [CommRing R]

namespace Bough
open Lens Spray


namespace Counts


lemma pick2 {T : Type} {x a b : T} {m : Multiset T}
    (h : x ::ₘ m = a ::ₘ b ::ₘ 0) :
    x = a ∧ m = b ::ₘ 0 ∨
    x = b ∧ m = a ::ₘ 0 := by
  have hx : x ∈ a ::ₘ b ::ₘ 0 := by rw [← h]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with ha|hb
  · subst x
    left; refine ⟨rfl, (Multiset.cons_inj_right a).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]
  · subst x
    right; refine ⟨rfl, (Multiset.cons_inj_right b).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]

lemma pick3 {T : Type} {x a b c : T} {m : Multiset T}
    (h : x ::ₘ m = a ::ₘ b ::ₘ c ::ₘ 0) :
    x = a ∧ m = b ::ₘ c ::ₘ 0 ∨
    x = b ∧ m = a ::ₘ c ::ₘ 0 ∨
    x = c ∧ m = a ::ₘ b ::ₘ 0 := by
  have hx : x ∈ a ::ₘ b ::ₘ c ::ₘ 0 := by rw [← h]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with ha|hb|hc
  · subst x
    left; refine ⟨rfl, (Multiset.cons_inj_right a).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]
  · subst x
    right; left; refine ⟨rfl, (Multiset.cons_inj_right b).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]
  · subst x
    right; right; refine ⟨rfl, (Multiset.cons_inj_right c).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]

lemma pick4 {T : Type} {x a b c d : T} {m : Multiset T}
    (h : x ::ₘ m = a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0) :
    x = a ∧ m = b ::ₘ c ::ₘ d ::ₘ 0 ∨
    x = b ∧ m = a ::ₘ c ::ₘ d ::ₘ 0 ∨
    x = c ∧ m = a ::ₘ b ::ₘ d ::ₘ 0 ∨
    x = d ∧ m = a ::ₘ b ::ₘ c ::ₘ 0 := by
  have hx : x ∈ a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 := by rw [← h]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with ha|hb|hc|hd
  · subst x
    left; refine ⟨rfl, (Multiset.cons_inj_right a).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]
  · subst x
    right; left; refine ⟨rfl, (Multiset.cons_inj_right b).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]
  · subst x
    right; right; left; refine ⟨rfl, (Multiset.cons_inj_right c).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]
  · subst x
    right; right; right; refine ⟨rfl, (Multiset.cons_inj_right d).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]

lemma pick5 {T : Type} {x a b c d e : T} {m : Multiset T}
    (h : x ::ₘ m = a ::ₘ b ::ₘ c ::ₘ d ::ₘ e ::ₘ 0) :
    x = a ∧ m = b ::ₘ c ::ₘ d ::ₘ e ::ₘ 0 ∨
    x = b ∧ m = a ::ₘ c ::ₘ d ::ₘ e ::ₘ 0 ∨
    x = c ∧ m = a ::ₘ b ::ₘ d ::ₘ e ::ₘ 0 ∨
    x = d ∧ m = a ::ₘ b ::ₘ c ::ₘ e ::ₘ 0 ∨
    x = e ∧ m = a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0 := by
  have hx : x ∈ a ::ₘ b ::ₘ c ::ₘ d ::ₘ e ::ₘ 0 := by rw [← h]; exact Multiset.mem_cons_self _ _
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
  rcases hx with ha|hb|hc|hd|he
  · subst x
    left; refine ⟨rfl, (Multiset.cons_inj_right a).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]
  · subst x
    right; left; refine ⟨rfl, (Multiset.cons_inj_right b).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]
  · subst x
    right; right; left; refine ⟨rfl, (Multiset.cons_inj_right c).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]
  · subst x
    right; right; right; left; refine ⟨rfl, (Multiset.cons_inj_right d).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]
  · subst x
    right; right; right; right; refine ⟨rfl, (Multiset.cons_inj_right e).mp (h.trans ?_)⟩
    simp only [Multiset.cons_swap]

lemma twin {T : Type} {a b c d : T} (h : a ::ₘ b ::ₘ 0 = c ::ₘ d ::ₘ 0) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  rcases pick2 h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inl ⟨ha,(Multiset.cons_inj_left _).mp hb⟩
  · exact Or.inr ⟨ha,(Multiset.cons_inj_left _).mp hb⟩

lemma triple {T : Type} {a b c d e f : T}
    (h : a ::ₘ b ::ₘ c ::ₘ 0 = d ::ₘ e ::ₘ f ::ₘ 0) :
    (a = d ∧ b = e ∧ c = f) ∨ (a = d ∧ b = f ∧ c = e) ∨
    (a = e ∧ b = d ∧ c = f) ∨ (a = e ∧ b = f ∧ c = d) ∨
    (a = f ∧ b = d ∧ c = e) ∨ (a = f ∧ b = e ∧ c = d) := by
  rcases pick3 h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rcases twin hb with ⟨hb,hc⟩|⟨hb,hc⟩ <;> subst_vars <;> simp

def succs (b : Block) : Block := b.map Nat.succ

lemma shifted {s t : Block} (h : s + succs t = t + succs s) : s = t := by
  apply Multiset.ext.mpr
  intro i
  induction i with
  | zero =>
    have a : 0 ∉ succs s := by simp [succs]
    have b : 0 ∉ succs t := by simp [succs]
    simpa [a,b] using congrArg (Multiset.count 0) h
  | succ i ih =>
    have u (l : Block) : (succs l).count (i+1) = l.count i := by
      exact Multiset.count_map_eq_count' Nat.succ l Nat.succ_injective i
    have q := congrArg (Multiset.count (i+1)) h
    simp only [Multiset.count_add,u,ih] at q
    omega

lemma transfer {s t w v : Block}
    (hs : w + s = v + succs s) (ht : w + t = v + succs t) : s = t := by
  apply shifted
  apply add_left_cancel (a := v)
  calc
    v + (s + succs t) = v + succs t + s := by ac_rfl
    _ = w + t + s := by rw [ht]
    _ = w + s + t := by ac_rfl
    _ = v + (t + succs s) := by rw [hs]; ac_rfl

end Counts

end Bough
end LeafSplit
end
