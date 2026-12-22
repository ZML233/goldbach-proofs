import Conjectures.Goldbach.TmShiftedTrialCore.Base
namespace ShiftTrial
variable {T : Table} {w : Bool}

abbrev Tape := ℤ → Bool
abbrev Config := Q × ℤ × Tape

def paint (f : Tape) : ℤ → Bits → ℤ → Bool
  | _, [], i => f i
  | s, b::l, i => if i=s then b else paint f (s+1) l i

lemma edit (f : Tape) (l r : Bits) (a b : Bool) (s i : ℤ) :
    paint f s (l ++ b::r) i =
    if i=s+l.length then b else paint f s (l ++ a::r) i := by
  induction l generalizing s with
  | nil => by_cases hi : i = s <;> simp [paint,hi]
  | cons x l ih =>
    simp only [List.cons_append,paint,List.length_cons,Nat.cast_add,Nat.cast_one]
    by_cases hi : i=s
    · rw [ite_eq_left hi,ite_eq_right (by omega : i ≠ s+((l.length:ℤ)+1)),ite_eq_left hi]
    · rw [ite_eq_right hi,ite_eq_right hi,ih,show s+1+l.length = s+((l.length:ℤ)+1) by omega]

lemma read (f : Tape) (l r : Bits) (a : Bool) :
    paint f 0 (l.reverse ++ a::r) l.length = a := by
  simpa using (edit f l.reverse r a a 0 l.length)

def embed (f : Tape) (c : C) : Config :=
  (c.1,c.2.1.length,paint f 0 (c.2.1.reverse ++ c.2.2))

def step (T : Table) (z : Config) : Option Config :=
  (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s, z.2.1 + (if r then 1 else -1 : ℤ),
      fun i => if i = z.2.1 then b else z.2.2 i)

theorem goR {q s : Q} {a b : Bool} (h : T q a = some (b,true,s))
    (f : Tape) (l r : Bits) :
    step T (embed f (q,l,a::r)) = some (embed f (s,b::l,r)) := by
  simp only [step,embed,read,h,Option.map_some,List.length_cons,Nat.cast_add,Nat.cast_one,
    List.reverse_cons,List.append_assoc,List.singleton_append,ite_true]
  have e : paint f 0 (l.reverse ++ b::r) =
      fun i => if i=(l.length:ℤ) then b else paint f 0 (l.reverse ++ a::r) i := by
    funext i
    simpa only [List.length_reverse,zero_add] using edit f l.reverse r a b 0 i
  rw [e] <;> rfl

theorem goL {q s : Q} {a b : Bool} (h : T q a = some (b,false,s))
    (f : Tape) (x : Bool) (l r : Bits) :
    step T (embed f (q,x::l,a::r)) = some (embed f (s,l,x::b::r)) := by
  simp only [step,embed,read,h,Option.map_some, Bool.false_eq_true, ite_false]
  have e : paint f 0 (l.reverse ++ x::b::r) =
      fun i => if i=((x::l).length:ℤ) then b else paint f 0 ((x::l).reverse ++ a::r) i := by
    funext i
    have he := edit f (x::l).reverse r a b 0 i
    rw [List.length_reverse,zero_add] at he
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using he
  rw [e,show ((x::l).length:ℤ) + -1 = l.length by simp] <;> rfl

def run (T : Table) (c : Config) (t : ℕ) :=
    Nat.rec (motive := fun _ => Option Config) (some c) (fun _ z => z.bind (step T)) t

theorem addRun {x y : Config} {t : ℕ} (h : run T x t = some y) (j : ℕ) :
    run T x (t+j) = run T y j := by
  induction j with
  | zero => exact h
  | succ j ih => exact congrArg (fun z : Option Config => z.bind (step T)) ih

def safe (n : ℕ) (z : Config) : Prop :=
  0 ≤ z.2.1 ∧ z.2.1 ≤ (n:ℤ)+1 ∧
  (z.1=2 → z.2.2 z.2.1=false) ∧ z.1 ≠ 14

def Travel (T : Table) (n : ℕ) (x y : Config) (k : ℕ) : Prop :=
  ∃ t ≤ k, run T x t = some y ∧
    ∀ j, j < t → ∃ z, run T x j = some z ∧ safe n z

lemma Travel.one {x y : Config} {n : ℕ} (h : step T x = some y) (hs : safe n x) :
    Travel T n x y 1 := by
  refine ⟨1,le_rfl,h,fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  exact ⟨x,rfl,hs⟩

lemma Travel.append {n a b : ℕ} {x y z : Config}
    (p : Travel T n x y a) (q : Travel T n y z b) :
    Travel T n x z (a+b) := by
  obtain ⟨j,hj,he,hp⟩ := p
  obtain ⟨k,hk,hf,hq⟩ := q
  refine ⟨j+k,by omega,(addRun he k).trans hf,fun i hi => ?_⟩
  by_cases hl : i < j
  · exact hp i hl
  obtain ⟨v,hv,hh⟩ := hq (i-j) (by omega)
  exact ⟨v,by rw [← Nat.add_sub_of_le (le_of_not_gt hl),addRun he]; exact hv,hh⟩

def size (c : C) := c.2.1.length + c.2.2.length

theorem P.length {c d : C} {k : ℕ} (p : P T c d k) : size c = size d := by
  induction p with
  | refl => rfl
  | right | left => simp [size]; omega
  | join _ _ h g => exact h.trans g
  | pad _ _ h => exact h

theorem P.realize {c d : C} {n k : ℕ} (p : P T c d k) (f : Tape) (hs : size c=n+2) :
    Travel T n (embed f c) (embed f d) k := by
  induction p with
  | refl c => exact ⟨0,le_rfl,rfl,by intro j hj; omega⟩
  | right h u v l r =>
    apply Travel.one (goR h f l r)
    simp only [size,List.length_cons] at hs
    simp only [safe,embed,read]
    exact ⟨by omega,by omega,v,u⟩
  | left h u v x l r =>
    apply Travel.one (goL h f x l r)
    simp only [size,List.length_cons] at hs
    simp only [safe,embed,read]
    exact ⟨by omega,by simp; omega,v,u⟩
  | join p _ ih jh => exact (ih hs).append (jh (p.length.symm.trans hs))
  | pad _ h ih =>
    obtain ⟨t,ht,hh⟩ := ih hs
    exact ⟨t,ht.trans h,hh⟩

end ShiftTrial
