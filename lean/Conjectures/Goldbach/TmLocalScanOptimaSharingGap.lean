import Mathlib

/- The first high output fixes the distance from every early state.
In a locally minimal scan the next state must be the initial one, so
a shared early state would force a common initial state. Without that
restriction, shift one start by a step on the longer cycle. -/
namespace SinglePulse

variable {k : ℕ}

def run (D : Fin k → Fin k) (p : Fin k) (t : ℕ) :=
  Nat.rec (motive := fun _ => Fin k) p (fun _ u => D u) t

lemma next (D : Fin k → Fin k) (p : Fin k) (t : ℕ) :
    run D p (t+1) = D (run D p t) := rfl

lemma add {D : Fin k → Fin k} {p q : Fin k} {s t : ℕ}
    (h : run D p s = run D q t) (w : ℕ) : run D p (s+w) = run D q (t+w) := by
  induction w with
  | zero => exact h
  | succ w ih => exact congrArg D ih

def test (D : Fin k → Fin k) (w : Fin k → Bool) (q : Fin k) (m : ℕ) :=
  ∀ t : ℕ, t+2 ≤ 2*m → w (run D q t) = decide (t+1 = m)
def small (D : Fin k → Fin k) (q : Fin k) (m : ℕ) :=
  ∃ slot : Fin m → Fin k, ∀ t : ℕ, t+2 ≤ 2*m → ∃ i, run D q t = slot i

variable {D : Fin k → Fin k} {w : Fin k → Bool} {p q : Fin k} {m n : ℕ}

lemma align (u : test D w p m) (v : test D w q n) {i j : ℕ}
    (hi : i < m) (hj : j < n) (e : run D p i = run D q j) : m+j = n+i := by
  have go {a b : ℕ} {r s : Fin k} (ca : test D w r a) (cb : test D w s b)
      {x y : ℕ} (hx : x < a) (hy : y < b) (h : run D r x = run D s y) : b+x ≤ a+y := by
    by_contra! bad
    have z := congrArg w (add h (a-1-x))
    rw [ca _ (by omega),cb _ (by omega),decide_eq_true (by omega),decide_eq_false (by omega)] at z
    contradiction
  exact Nat.le_antisymm (go v u hj hi e.symm) (go u v hi hj e)

lemma inj (u : test D w p m) : Function.Injective (fun i : Fin m => run D p i.val) := by
  intro i j e
  have := align u u i.isLt j.isLt e
  exact Fin.ext (by omega)

lemma cycle (hm : 2 ≤ m) (u : test D w p m) (a : small D p m) : run D p m = p := by
  classical
  obtain ⟨f,h⟩ := a
  choose g hg using fun i : Fin m => h i.val (by omega)
  have gi : Function.Injective g := by
    intro i j e
    exact inj u ((hg i).trans ((congrArg f e).trans (hg j).symm))
  obtain ⟨x,hx⟩ := h m (by omega)
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective gi x
  have z := hx.trans (hg i).symm
  by_cases hi : i.val = 0
  · rw [z,hi]; rfl
  have eq := congrArg w (add z (m-1-i.val))
  rw [u _ (by omega),u _ (by omega),decide_eq_false (by omega),decide_eq_true (by omega)] at eq
  contradiction

lemma apart (hn : 2 ≤ n) (u : test D w p n) (v : test D w q (n+1))
    (a : small D p n) (b : small D q (n+1)) : 2*n+1 ≤ k := by
  have clash (i : Fin n) (j : Fin (n+1)) (e : run D p i.val = run D q j.val) : False := by
    have hz := align u v i.isLt j.isLt e
    have eq := add e (n-i.val)
    rw [show i.val+(n-i.val)=n by omega, show j.val+(n-i.val)=n+1 by omega,
        cycle hn u a,cycle (by omega) v b] at eq
    have := align u v (i:=0) (j:=0) (by omega) (by omega) eq
    omega
  let f : Fin n ⊕ Fin (n+1) → Fin k :=
    Sum.elim (fun i => run D p i.val) (fun i => run D q i.val)
  have hi : Function.Injective f := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (inj u e)
    · exact (clash i j e).elim
    · exact (clash j i e.symm).elim
    · exact congrArg Sum.inr (inj v e)
  have := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_sum,Fintype.card_fin] at this
  omega

end SinglePulse

namespace SinglePulse

variable {k : ℕ}

def clk {a : ℕ} (h : 0 < a) (t : ℕ) : Fin a := ⟨t % a,Nat.mod_lt _ h⟩

lemma tick {a : ℕ} (h : 0 < a) (t : ℕ) : clk h (t+1) = clk h ((clk h t).val+1) := by
  apply Fin.ext
  exact (Nat.mod_add_mod _ _ _).symm

lemma lift {X : Type} [Fintype X] [Nonempty X] (card : Fintype.card X ≤ k)
    (d : X → X) (w : X → Bool) :
    ∃ (D : Fin k → Fin k) (W : Fin k → Bool) (f : X → Fin k),
      (∀ x, D (f x) = f (d x)) ∧ (∀ x, W (f x) = w x) := by
  classical
  let f := fun x => Fin.castLE card (Fintype.equivFin X x)
  have i : Function.Injective f := fun x y e =>
    (Fintype.equivFin X).injective (Fin.ext (congrArg (@Fin.val k) e))
  have canc := Function.leftInverse_invFun i
  refine ⟨fun z => f (d (Function.invFun f z)),fun z => w (Function.invFun f z),f,?_,?_⟩
  · exact fun x => congrArg (fun a => f (d a)) (canc x)
  · exact fun x => congrArg w (canc x)

lemma ringScan {m : ℕ} (h : 0 < m) (D : Fin k → Fin k) (W : Fin k → Bool) (f : Fin m → Fin k)
    (s : ∀ x, D (f x) = f (clk h (x.val+1))) (o : ∀ x, W (f x) = decide (x.val+1=m)) :
    test D W (f (clk h 0)) m ∧ small D (f (clk h 0)) m := by
  have r (t) : run D (f (clk h 0)) t = f (clk h t) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [next,ih,s,← tick]
  refine ⟨?_,f,fun t _ => ⟨_,r t⟩⟩
  intro t ht
  rw [r,o]
  change decide (t % m + 1 = m) = _
  by_cases a : t < m
  · rw [Nat.mod_eq_of_lt a]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [decide_eq_false (by omega),decide_eq_false (by omega)]

lemma solo {m : ℕ} (h : 0 < m) (z : m ≤ k) :
    ∃ D w p, test (k:=k) D w p m := by
  letI : NeZero m := ⟨h.ne'⟩
  obtain ⟨D,W,f,s,o⟩ := lift (X:=Fin m) (by simpa using z : Fintype.card (Fin m) ≤ k)
    (fun i => clk h (i.val+1)) (fun x => decide (x.val+1=m))
  exact ⟨D,W,_,(ringScan h D W f s o).1⟩

lemma split {n : ℕ} (hn : 2 ≤ n) (z : 2*n+1 ≤ k) :
    ∃ D w p q, test (k:=k) D w p n ∧ test D w q (n+1) ∧ small D p n ∧ small D q (n+1) := by
  have h : 0 < n := by omega
  have h' : 0 < n+1 := by omega
  have c : Fintype.card (Fin n ⊕ Fin (n+1)) ≤ k := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨D,W,f,s,o⟩ := lift c
    (Sum.map (fun x => clk h (x.val+1)) (fun x => clk h' (x.val+1)))
    (Sum.elim (fun x => decide (x.val+1=n)) (fun x => decide (x.val+1=n+1)))
  have a := ringScan h D W (fun x => f (.inl x)) (fun x => s (.inl x)) (fun x => o (.inl x))
  have b := ringScan h' D W (fun x => f (.inr x)) (fun x => s (.inr x)) (fun x => o (.inr x))
  exact ⟨D,W,_,_,a.1,b.1,a.2,b.2⟩
end SinglePulse

open SinglePulse in
theorem Conjectures.Goldbach.TmLocalScanOptimaSharingGap : (by
  exact
    ∀ n k : ℕ, 2 ≤ n →
      let run := fun (D : Fin k → Fin k) (q : Fin k) (t : ℕ) =>
        Nat.rec (motive := fun _ => Fin k) q (fun _ u => D u) t
      let test := fun (D : Fin k → Fin k) (w : Fin k → Bool) (q : Fin k) (m : ℕ) =>
        ∀ t : ℕ, t+2 ≤ 2*m → w (run D q t) = decide (t+1 = m)
      let small := fun (D : Fin k → Fin k) (q : Fin k) (m : ℕ) =>
        ∃ slot : Fin m → Fin k, ∀ t : ℕ, t+2 ≤ 2*m → ∃ i, run D q t = slot i
      (∀ m : ℕ, 2 ≤ m → ((∃ D w q, test D w q m) ↔ m ≤ k)) ∧
      (∀ limit : Bool,
        (∃ D w p q, test D w p n ∧ test D w q (n+1) ∧
           (limit = true → small D p n ∧ small D q (n+1))) ↔
           (if limit then 2*n+1 else n+1) ≤ k)) := by
  intro n k h run test small
  have lower (m) {D w p} (u : test D w p m) : m ≤ k := by
    simpa using Fintype.card_le_of_injective _ (SinglePulse.inj u)
  constructor
  · intro m hm
    constructor
    · rintro ⟨D,w,p,u⟩
      exact lower _ u
    · exact SinglePulse.solo (by omega)
  intro limit
  constructor
  · rintro ⟨D,w,p,q,u,v,t⟩
    cases limit
    · exact lower _ v
    · obtain ⟨a,b⟩ := t rfl
      exact SinglePulse.apart h u v a b
  cases limit
  · intro z
    obtain ⟨D,w,q,u⟩ := SinglePulse.solo (m:=n+1) (k:=k) (by omega) z
    refine ⟨D,w,D q,q,?_,u,by simp⟩
    intro t ht
    have e := SinglePulse.add (D:=D) (p:=D q) (q:=q) (s:=0) (t:=1) rfl t
    rw [zero_add,add_comm 1] at e
    change w (SinglePulse.run D (D q) t) = _
    rw [e,u _ (by omega)]
    simp
  · intro z
    obtain ⟨D,w,p,q,a,b,c⟩ := SinglePulse.split h (k:=k) z
    exact ⟨D,w,p,q,a,b,fun _ => c⟩
