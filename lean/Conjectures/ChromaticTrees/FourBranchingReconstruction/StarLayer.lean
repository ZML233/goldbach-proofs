import Conjectures.ChromaticTrees.FourBranchingReconstruction.StarLayout

/- At the first weight with a difference, only single-vertex terms
   contribute. A terminal at gap g has a simple pole at −u⁽ᵍ⁾. -/
noncomputable section
namespace StarCompare
open Finset SimpleGraph ForestSignature TwigTree Classical FourBoughs FourHub Polynomial

variable {n : ℕ} {G H : SimpleGraph (Fin n)}
variable {g h k l j : ℕ}

variable {x y : Row} {A B C D E O : Bag} {d : ℕ}

def seen (d : ℕ) (A E : Bag) := A ≠ E ∧ (A.card = d ∨ E.card = d)
def token (d : ℕ) (A E : Bag) : F[X] :=
  if A ≠ E ∧ A.card = d then packet A else 0
def diff (d : ℕ) (A E : Bag) := token d A E - token d E A

def lit (d : ℕ) (x y : Row) :=
  seen d x.a y.a ∨ seen d x.b y.b ∨ seen d x.c y.c ∨
    (x.o ≠ y.o ∧ (x.o.card+2=d ∨ y.o.card+2=d))

structure Band (g h k : ℕ) (x y : Row) (d : ℕ) : Prop where
  two : 2 ≤ d
  some : lit d x y
  lowA : x.a ≠ y.a → d ≤ x.a.card ∧ d ≤ y.a.card
  lowB : x.b ≠ y.b → d ≤ x.b.card ∧ d ≤ y.b.card
  lowC : x.c ≠ y.c → d ≤ x.c.card ∧ d ≤ y.c.card
  lowO : x.o ≠ y.o → d ≤ x.o.card+2 ∧ d ≤ y.o.card+2
  eqn : port g * rail h * rail k * diff d x.a y.a +
    X^2 * port g * port h * port k * diff (d-2) x.o y.o +
    rail g * port h * rail k * diff d x.b y.b +
    rail g * rail h * port k * diff d x.c y.c = 0

lemma Match.band (p : Match G H g h k x y) (ne : x ≠ y) :
    ∃ d, Band g h k x y d := by
  have ex : ∃ d, lit d x y := by
    by_cases a : x.a = y.a
    · by_cases b : x.b = y.b
      · by_cases c : x.c = y.c
        · have t : x.o ≠ y.o := by
            intro t
            apply ne
            cases x; cases y
            simp_all
          exact ⟨_,Or.inr (Or.inr (Or.inr ⟨t,Or.inl rfl⟩))⟩
        exact ⟨_,Or.inr (Or.inr (Or.inl ⟨c,Or.inl rfl⟩))⟩
      exact ⟨_,Or.inr (Or.inl ⟨b,Or.inl rfl⟩)⟩
    exact ⟨_,Or.inl ⟨a,Or.inl rfl⟩⟩
  let d := Nat.find ex
  have z : lit d x y := Nat.find_spec ex
  obtain ⟨a,b,c⟩ := p.left.size
  obtain ⟨e,f,i⟩ := p.right.size
  have hd : 2 ≤ d := by
    unfold lit seen at z
    omega
  have va (n : x.a ≠ y.a) : d ≤ x.a.card ∧ d ≤ y.a.card :=
    ⟨Nat.find_min' ex (Or.inl ⟨n,Or.inl rfl⟩),Nat.find_min' ex (Or.inl ⟨n,Or.inr rfl⟩)⟩
  have vb (n : x.b ≠ y.b) : d ≤ x.b.card ∧ d ≤ y.b.card :=
    ⟨Nat.find_min' ex (Or.inr (Or.inl ⟨n,Or.inl rfl⟩)),
     Nat.find_min' ex (Or.inr (Or.inl ⟨n,Or.inr rfl⟩))⟩
  have vc (n : x.c ≠ y.c) : d ≤ x.c.card ∧ d ≤ y.c.card :=
    ⟨Nat.find_min' ex (Or.inr (Or.inr (Or.inl ⟨n,Or.inl rfl⟩))),
     Nat.find_min' ex (Or.inr (Or.inr (Or.inl ⟨n,Or.inr rfl⟩)))⟩
  have vo (n : x.o ≠ y.o) : d ≤ x.o.card+2 ∧ d ≤ y.o.card+2 :=
    ⟨Nat.find_min' ex (Or.inr (Or.inr (Or.inr ⟨n,Or.inl rfl⟩))),
     Nat.find_min' ex (Or.inr (Or.inr (Or.inr ⟨n,Or.inr rfl⟩)))⟩
  refine ⟨d,hd,z,va,vb,vc,vo,?_⟩
  let s : Mask := ⟨decide (x.a=y.a),decide (x.o=y.o),decide (x.b=y.b),decide (x.c=y.c)⟩
  have keep := keep_eq (dat g h k x) (dat g h k y) s rfl rfl rfl rfl p.arms
    (by simp [s,dat]) (by simp [s,dat]) (by simp [s,dat]) (by simp [s,dat])
  have sa : Above (dat g h k x) s (d-1) := by
    simp only [Above,s,dat,decide_eq_false_iff_not,ite_true]
    exact ⟨fun n => by have := va n; omega,fun n => by have := vo n; omega,
      fun n => by have := vb n; omega,fun n => by have := vc n; omega⟩
  have sb : Above (dat g h k y) s (d-1) := by
    simp only [Above,s,dat,decide_eq_false_iff_not,ite_true]
    exact ⟨fun n => by have := va n; omega,fun n => by have := vo n; omega,
      fun n => by have := vb n; omega,fun n => by have := vc n; omega⟩
  have q := p.same.layer_eq sa sb keep
  have ta (L M : Bag) (hp : 2 ≤ L.card) :
      cardTerm (d-1) (L.card-1) (decide (L=M)) L = token d L M := by
    have t : L.card-1 = d-1 ↔ L.card = d := by omega
    by_cases h : L=M <;> simp [cardTerm,present,token,t,h]
  have ot (L M : Bag) :
      cardTerm (d-1) (L.card+1) (decide (L=M)) L = token (d-2) L M := by
    have t : L.card+1 = d-1 ↔ L.card = d-2 := by omega
    by_cases h : L=M <;> simp [cardTerm,present,token,t,h]
  simp only [layer,dat,s,ite_true] at q
  have ed (L M : Bag) : decide (L=M) = decide (M=L) := by simp [eq_comm]
  rw [ta _ _ a,ot,ta _ _ b,ta _ _ c,ed x.a y.a,
    ed x.b y.b,ed x.c y.c,
    ed x.o y.o,ta _ _ e,ot,ta _ _ f,ta _ _ i] at q
  unfold diff
  linear_combination q

lemma Band.active (m : Band g h k x y d) :
    seen d x.a y.a ∨ seen d x.b y.b ∨ seen d x.c y.c ∨ seen (d-2) x.o y.o := by
  rcases m.some with a|b|c|⟨z,s⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl c))
  exact Or.inr (Or.inr (Or.inr ⟨z,by omega⟩))

lemma diff_off (w : ¬ seen d A E) : diff d A E = 0 := by
  unfold seen at w
  by_cases t : A=E
  · simp [diff,t]
  have a : A.card ≠ d := fun s => w ⟨t,Or.inl s⟩
  have b : E.card ≠ d := fun s => w ⟨t,Or.inr s⟩
  simp [diff,token,a,b]

lemma eval_off (hi : 0 < j) (a : TwigTree.good A) (b : TwigTree.good E)
    (u : eval (-(u0^j)) (diff d A E) = 0) : ¬ seen d A E := by
  intro w
  have f := w.1
  simp only [diff,token,Ne,f,f.symm,not_false_eq_true,true_and,eval_sub,sub_eq_zero] at u
  by_cases p : A.card = d
  · rw [ite_eq_left p] at u
    by_cases q : E.card = d
    · rw [ite_eq_left q,packet_shift j a,packet_shift j b] at u
      exact f (shifted_inj a b hi u)
    rw [ite_eq_right q,Polynomial.eval_zero] at u
    exact packet_nonzero _ a u
  have q := w.2.resolve_left p
  rw [ite_eq_right p,ite_eq_left q,Polynomial.eval_zero] at u
  exact packet_nonzero _ b u.symm

lemma port_ne (a : 0 < g) : port g ≠ 0 := C_ne_zero.mpr (delta_ne a)
lemma rail_ne (g : ℕ) : rail g ≠ 0 := by
  have e : eval 0 (rail g) ≠ 0 := by
    simp only [rail,eval_add,eval_X,eval_C,zero_add]
    exact pow_ne_zero _ u0_ne
  intro h
  rw [h,Polynomial.eval_zero] at e
  exact e rfl

lemma rail_eval (g h : ℕ) :
    eval (-(u0^g)) (rail h) = u0^h-u0^g := by
  simp [rail,sub_eq_add_neg,add_comm]

lemma rail_out (ne : g ≠ h) : u0^h-u0^g ≠ 0 := by
  intro e
  have v : (X:ℚ[X])^h = X^g := by
    apply inc_inj
    rw [map_pow,map_pow]
    exact sub_eq_zero.mp e
  have u := congrArg natDegree v
  simp at u
  exact ne u.symm

end StarCompare
