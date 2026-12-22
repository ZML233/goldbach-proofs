import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs
namespace Walk
abbrev Tape := ℤ → Bool
abbrev Z := Fin 18 × ℤ × Tape
abbrev Table := Fin 18 → Bool → Option (Bool × Bool × Fin 18)
def tick (T : Table) (z : Z) : Option Z :=
  (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)

structure Env where
  T : Table
  b : ℤ
  top : ℤ

def OK (e : Env) (t : ℕ) (z : ℕ → Z) (i : ℕ) :=
  tick e.T (z i) = some (z (i+1)) ∧ e.b ≤ (z i).2.1 ∧
  (z i).2.1 ≤ e.top ∧ ((z i).1 = 8 → i=t) ∧ ((z i).1 ≠ 3 ∧ (z i).1 ≠ 4 ∧ (z i).1 ≠ 14) ∧ (z i).1 ≠ 10

def Run (e : Env) (l : ℕ) (A B : Z) :=
  ∀ (z : ℕ → Z), (∀ i, z (i+1) = (tick e.T (z i)).getD (z i)) →
    ∀ t, z t = A → z (t+l) = B ∧ ∀ i, t ≤ i → i < t+l → OK e t z i

variable {e : Env} {l m : ℕ} {A B C : Z}

lemma Run.join (h : Run e l A B) (g : Run e m B C) (hn : B.1 ≠ 8 := by dsimp only; decide) : Run e (l+m) A C := by
  intro z hz t ht
  obtain ⟨hb,h1⟩ := h z hz t ht
  obtain ⟨hc,h2⟩ := g z hz _ hb
  rw [← Nat.add_assoc]
  refine ⟨hc, ?_⟩
  intro i hi hi'
  by_cases h : i < t+l
  · exact h1 i hi h
  obtain ⟨a,b,c,d,f⟩ := h2 i (by omega) hi'
  exact ⟨a,b,c,fun eq => (hn (by rw [← hb, ← d eq]; exact eq)).elim,f⟩

def put (f : Tape) (x : ℤ) (v : Bool) : Tape := fun i => if i=x then v else f i
def paint (f : Tape) (x y : ℤ) (v : Bool) : Tape := fun i => if x ≤ i ∧ i ≤ y then v else f i

lemma one {a c : Fin 18} {v r w : Bool} {x : ℤ} {f : Tape}
    (h : e.T a w = some (v,r,c)) (hr : f x = w) (hl : e.b ≤ x) (hu : x ≤ e.top)
    (ha : a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 14) (hb : a ≠ 10) :
    Run e 1 (a,x,f) (c,x+(if r then 1 else -1),put f x v) := by
  intro z hz t ht
  have step : tick e.T (z t) = some (c,x+(if r then 1 else -1),put f x v) := by
    rw [ht]; simp [tick, hr, h]; rfl
  have he := hz t
  rw [step] at he
  refine ⟨he, ?_⟩
  intro i hi hi'
  have : i = t := by omega
  subst i
  exact ⟨step.trans (congrArg some he.symm), by rw [ht]; exact ⟨hl,hu,fun _ => rfl,ha,hb⟩⟩

lemma left {a : Fin 18} {w v : Bool} (h : e.T a w = some (v,false,a))
    (ha : a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 14) (hb : a ≠ 10) (hn : a ≠ 8) (f : Tape) (x : ℤ) (l : ℕ)
    (hl : e.b ≤ x-l+1) (hu : x ≤ e.top)
    (hr : ∀ i, x-l < i → i ≤ x → f i = w) :
    Run e l (a,x,f) (a,x-l,paint f (x-l+1) x v) := by
  induction l with
  | zero =>
    have hp : paint f (x-↑(0:ℕ)+1) x v = f := by funext i; unfold paint; split <;> grind
    rw [hp]; simp [Run]; grind
  | succ l ih =>
    have hi := ih (by omega) (by intros; apply hr <;> omega)
    have hs : paint f (x-l+1) x v (x-l) = w := by
      unfold paint; split
      · omega
      · apply hr <;> omega
    have hj := hi.join (one h hs (by omega) (by omega) ha hb) hn
    have hp : put (paint f (x-l+1) x v) (x-l) v = paint f (x-↑(l+1)+1) x v := by
      funext i; unfold put paint; split_ifs <;> first | rfl | omega
    rw [hp, show x-↑l+(if false then (1:ℤ) else -1) = x-↑(l+1) by simp; omega] at hj
    exact hj

lemma right {a : Fin 18} {w v : Bool} (h : e.T a w = some (v,true,a))
    (ha : a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 14) (hb : a ≠ 10) (hn : a ≠ 8) (f : Tape) (x : ℤ) (l : ℕ)
    (hl : e.b ≤ x) (hu : x+l-1 ≤ e.top)
    (hr : ∀ i, x ≤ i → i < x+l → f i = w) :
    Run e l (a,x,f) (a,x+l,paint f x (x+l-1) v) := by
  induction l with
  | zero =>
    have hp : paint f x (x+↑(0:ℕ)-1) v = f := by funext i; unfold paint; split <;> grind
    rw [hp]; simp [Run]; grind
  | succ l ih =>
    have hi := ih (by omega) (by intros; apply hr <;> omega)
    have hs : paint f x (x+l-1) v (x+l) = w := by
      unfold paint; split
      · omega
      · apply hr <;> omega
    have hj := hi.join (one h hs (by omega) (by omega) ha hb) hn
    have hp : put (paint f x (x+l-1) v) (x+l) v = paint f x (x+↑(l+1)-1) v := by
      funext i; unfold put paint; split_ifs <;> first | rfl | omega
    rw [hp, show x+↑l+(if true then (1:ℤ) else -1) = x+↑(l+1) by simp; omega] at hj
    exact hj


def act (v r : Bool) (s : Fin 18) := some (v,r,s)
structure Rules (T : Table) (r : Bool) : Prop where
  t1 : T 8 true = act true false 11
  t2 : T 11 r = act false false 11
  t3 : T 11 (!r) = act false false 5
  t4 : T 5 false = act true false 5
  t5 : T 5 true = act true false 12
  t6 : T 12 false = act true true 15
  t7 : T 12 true = act true true 6
  t8 : T 15 true = act false true 2
  t9 : T 2 true = act true true 2
  t10 : T 2 false = act true true 6
  t11 : T 6 true = act false true 6
  t12 : T 6 false = act (!r) true 7
  t13 : T 7 false = act r true 7
  t14 : T 7 true = act r true 8

variable {r : Bool} {j x z s : ℕ}
def mid (e : Env) (g : Tape) (j : ℕ) (r : Bool) (u y : ℤ) (p : ℕ) : Tape :=
  fun i => if e.b ≤ i ∧ i ≤ e.top then
    if i < u then decide (i ≠ u-j-1 ∧ i < u-p) else
    if i=u then !r else if i < y then r else true
    else g i

lemma last (h : Rules e.T r) (u y : ℤ) (d : ℕ) (F : Tape)
    (lo : e.b ≤ u) (eq : u+1+d=y) (hi : y ≤ e.top)
    (a : ∀ i, u ≤ i → i < y → F i = false) (b : F y = true) :
    Run e (1+d+1) (6,u,F) (8,y+1,put (paint (put F u (!r)) (u+1) (y-1) r) y r) := by
  have A : Run e 1 (6,u,F) (7,u+1,put F u (!r)) :=
    one h.t12 (a u le_rfl (by omega)) lo (by omega) (by decide) (by decide)
  have B := right (e:=e) h.t13 (by decide) (by decide) (by decide) (put F u (!r)) (u+1) d
    (by omega) (by omega) (by
      intro i hi hj
      unfold put
      rw [ite_eq_right (by omega)]
      apply a <;> omega)
  rw [eq] at B
  have C := one (e:=e) (f:=paint (put F u (!r)) (u+1) (y-1) r) (x:=y) h.t14
    (by unfold paint put; split_ifs <;> first | exact b | omega) (by omega) hi (by decide) (by decide)
  exact (A.join B).join C
set_option maxHeartbeats 3000000 in
lemma round (h : Rules e.T r) (g : Tape) (u y : ℤ) (p d : ℕ)
    (hj : 2 ≤ j) (hp : p < j) (hd : 1 ≤ d) (lo : e.b ≤ u-j-1)
    (eq : u+1+d=y) (hi : y ≤ e.top) :
    Run e (2*d+2*p+7) (8,y,mid e g j r u y p)
      (8,y+1,mid e g j r (if p+1=j then u+1 else u) (y+1) ((p+1) % j)) := by
  let a := u-1-p
  let F := mid e g j r u y p
  let F1 := put F y true
  let F2 := paint F1 (u+1) (y-1) false
  let F3 := put F2 u false
  let F4 := paint F3 (a+1) (u-1) true
  let F5 := put F4 a true
  let F6 := put F5 (a-1) true
  have A : Run e 1 (8,y,F) (11,y-1,F1) := by
    apply one h.t1 _ (by omega) hi (by decide) (by decide)
    unfold F mid; grind
  have B : Run e d (11,y-1,F1) (11,u,F2) := by
    have H := left (e:=e) h.t2 (by decide) (by decide) (by decide) F1 (y-1) d
      (by omega) (by omega) (by intro i hi hj; unfold F1 put F mid; grind)
    rw [show y-1-↑d=u by omega] at H
    exact H
  have C : Run e 1 (11,u,F2) (5,u-1,F3) := by
    apply one h.t3 _ (by omega) (by omega) (by decide) (by decide)
    unfold F2 F1 paint put F mid; grind
  have D : Run e p (5,u-1,F3) (5,a,F4) := by
    apply left h.t4 (by decide) (by decide) (by decide) _ _ _ (by omega) (by omega)
    intro i h1 h2; unfold F3 F2 F1 paint put F mid; grind
  have E : Run e 1 (5,a,F4) (12,a-1,F5) := by
    apply one h.t5 _ (by omega) (by omega) (by decide) (by decide)
    unfold F4 F3 F2 F1 paint put F mid; grind
  have pre := (((A.join B).join C).join D).join E
  have off : ∀ i, u ≤ i → i < y → F6 i = false := by
    intro i h1 h2; unfold F6 F5 F4 F3 F2 paint put; grind
  have endbit : F6 y = true := by unfold F6 F5 F4 F3 F2 F1 paint put; grind
  by_cases hc : p+1=j
  · rw [ite_eq_left hc,hc,Nat.mod_self]
    have P : Run e 1 (12,a-1,F5) (15,a,F6) := by
      have H := one (e:=e) (x:=a-1) (f:=F5) h.t6
        (by unfold F5 F4 F3 F2 F1 paint put F mid; grind)
        (by omega) (by omega) (by decide) (by decide)
      simp only [ite_true,sub_add_cancel] at H
      exact H
    let G := put F6 a false
    let G1 := paint G (a+1) (u-1) true
    let G2 := put G1 u true
    have Q : Run e 1 (15,a,F6) (2,a+1,G) := by
      apply one h.t8 _ (by omega) (by omega) (by decide) (by decide)
      unfold F6 F5 put; grind
    have R : Run e p (2,a+1,G) (2,u,G1) := by
      have H := right (e:=e) h.t9 (by decide) (by decide) (by decide) G (a+1) p
        (by omega) (by omega) (by intro i h1 h2; unfold G F6 F5 F4 put paint; grind)
      rw [show a+1+↑p=u by omega] at H
      exact H
    have S : Run e 1 (2,u,G1) (6,u+1,G2) := by
      apply one h.t10 _ (by omega) (by omega) (by decide) (by decide)
      have v := off u le_rfl (by omega)
      unfold G1 G paint put; grind
    have L := last h (u+1) y (d-1) G2 (by omega) (by omega) hi
      (by intro i h1 h2; have v := off i (by omega) h2; unfold G2 G1 G paint put; grind)
      (by unfold G2 G1 G paint put; grind)
    have H := ((((pre.join P).join Q).join R).join S).join L
    have he : put (paint (put G2 (u+1) (!r)) (u+1+1) (y-1) r) y r =
        mid e g j r (u+1) (y+1) 0 := by
      funext i; unfold G2 G1 G F6 F5 F4 F3 F2 F1 F paint put mid
      by_cases il : i < a-1
      · have h1 : i ≠ u-j-1 ∧ i < u-↑p := by omega
        have h2 : i ≠ u+1-j-1 ∧ i < u+1-↑(0:ℕ) := by omega
        simp only [h1,h2]; grind
      · grind (splits := 40)
    rw [he,show 1+d+1+p+1+1+1+p+1+(1+(d-1)+1)=2*d+2*p+7 by omega] at H
    exact H
  · rw [ite_eq_right hc,Nat.mod_eq_of_lt (by omega : p+1<j)]
    have P : Run e 1 (12,a-1,F5) (6,a,F6) := by
      have H := one (e:=e) (x:=a-1) (f:=F5) h.t7
        (by unfold F5 F4 F3 F2 F1 paint put F mid; grind)
        (by omega) (by omega) (by decide) (by decide)
      simp only [ite_true,sub_add_cancel] at H
      exact H
    let G := paint F6 a (u-1) false
    have Q : Run e (p+1) (6,a,F6) (6,u,G) := by
      have H := right (e:=e) h.t11 (by decide) (by decide) (by decide) F6 a (p+1)
        (by omega) (by omega) (by intro i h1 h2; unfold F6 F5 F4 put paint; grind)
      rw [show a+↑(p+1)=u by omega] at H
      exact H
    have L := last h u y d G (by omega) eq hi
      (by intro i h1 h2; have v := off i h1 h2; unfold G paint; grind)
      (by unfold G paint; grind)
    have H := ((pre.join P).join Q).join L
    have he : put (paint (put G u (!r)) (u+1) (y-1) r) y r =
        mid e g j r u (y+1) (p+1) := by
      funext i; unfold G F6 F5 F4 F3 F2 F1 F paint put mid; grind (splits := 40)
    rw [he,show 1+d+1+p+1+1+(p+1)+(1+d+1)=2*d+2*p+7 by omega] at H
    exact H

def time (j x z s : ℕ) := ∑ i ∈ Finset.range s,
  (2*(z+i-((x+i)/j)) + 2*((x+i) % j) + 9)

lemma divstep (hj : 2 ≤ j) (n : ℕ) :
    (n+1)/j = if n % j+1=j then n/j+1 else n/j := by
  have a := Nat.mod_add_div n j
  have b := Nat.mod_lt n (by omega : 0 < j)
  have c : n+1 = n % j+1+j*(n/j) := by omega
  conv => lhs; rw [c, Nat.add_mul_div_left _ _ (by omega : 0 < j)]
  split
  next h => rw [h,Nat.div_self (by omega)]; omega
  next h => rw [Nat.div_eq_of_lt (by omega)]; omega

lemma bound (hj : 2 ≤ j) (hx : x<j) (s : ℕ) : (x+s)/j ≤ s := by
  induction s with
  | zero => simp [Nat.div_eq_of_lt hx]
  | succ s ih => rw [← Nat.add_assoc, divstep hj]; split <;> omega

lemma prod (k : ℕ) : k*(k-1)+k=k*k := by
  cases k <;> simp; ring

set_option maxHeartbeats 900000 in
lemma clock (hj : 2 ≤ j) (hx : x<j) (z s : ℕ) :
    let k := (x+s)/j
    time j x z s+(j+1)*(j*k*(k-1)+2*k*((x+s) % j)) = s*(2*z+2*x+2*s+7) := by
  dsimp only
  induction s with
  | zero => simp [time,Nat.div_eq_of_lt hx]
  | succ s ih =>
    have b := Nat.mod_lt (x+s) (by omega : 0 < j)
    have c := Nat.mod_add_div (x+s) j
    have d := Nat.sub_add_cancel (show (x+s)/j ≤ z+s from by have := bound hj hx s; omega)
    have p := prod ((x+s)/j)
    unfold time at *
    rw [Finset.sum_range_succ, ← Nat.add_assoc x s 1, divstep hj, ← Nat.mod_add_mod (x+s) j 1]
    split
    next h =>
      rw [h,Nat.mod_self,Nat.add_sub_cancel]
      nlinarith [congrArg (fun a => (j+1)*j*a) p,congrArg (fun a => 2*((x+s)/j)*(j+1)*a) h]
    next h =>
      rw [Nat.mod_eq_of_lt (by omega : (x+s) % j+1<j)]
      nlinarith
def path (e : Env) (A : Z) : ℕ → Z
  | 0 => A
  | t+1 => (tick e.T (path e A t)).getD (path e A t)

def point (e : Env) (g : Tape) (r : Bool) (t : ℤ) (j x z s : ℕ) : Z :=
  (8,t+z+2+s,mid e g j r (t+↑((x+s)/j)) (t+z+2+s) ((x+s) % j))

lemma advance (h : Rules e.T r) (g : Tape) (t : ℤ) (hj : 2 ≤ j) (hx : x<j)
    (lo : e.b = t-j-1) (hi : t+z+2+s ≤ e.top) :
    Run e (2*(z+s-((x+s)/j))+2*((x+s) % j)+9)
      (point e g r t j x z s) (point e g r t j x z (s+1)) := by
  have b := bound hj hx s
  have nonneg := Int.natCast_nonneg ((x+s)/j)
  have H := round h g (t+↑((x+s)/j)) (t+z+2+s) ((x+s) % j) (z+s-((x+s)/j)+1)
    hj (Nat.mod_lt _ (by omega)) (by omega) (by omega) (by omega) hi
  unfold point
  rw [← Nat.add_assoc x s 1, divstep hj, ← Nat.mod_add_mod (x+s) j 1,
    show t+↑(if (x+s) % j+1=j then (x+s)/j+1 else (x+s)/j) =
      (if (x+s) % j+1=j then t+↑((x+s)/j)+1 else t+↑((x+s)/j)) by split <;> omega,
    show t+↑z+2+↑(s+1) = t+↑z+2+↑s+1 by omega]
  rw [show 2*(z+s-(x+s)/j+1)+2*((x+s) % j)+7 =
    2*(z+s-(x+s)/j)+2*((x+s) % j)+9 by omega] at H
  exact H

end Walk
open Walk
theorem Conjectures.Goldbach.TmWalkingResidueWindow : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (v r : Bool) (s : Fin 18) => some (v,r,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)
    ∀ r : Bool,
    T 8 true = a true false 11 → T 11 r = a false false 11 →
    T 11 (!r) = a false false 5 → T 5 false = a true false 5 →
    T 5 true = a true false 12 → T 12 false = a true true 15 →
    T 12 true = a true true 6 → T 15 true = a false true 2 →
    T 2 true = a true true 2 → T 2 false = a true true 6 →
    T 6 true = a false true 6 → T 6 false = a (!r) true 7 →
    T 7 false = a r true 7 → T 7 true = a r true 8 →
    let steps := fun (j x z s : ℕ) => ∑ i ∈ Finset.range s,
      (2*(z+i-((x+i)/j)) + 2*((x+i) % j) + 9)
    let cut := fun (g : ℤ → Bool) (t : ℤ) (j x z m s : ℕ) =>
      let h := t+z+2
      let u := t+↑((x+s)/j)
      ((8,h+s,fun i => if t-j-1 ≤ i ∧ i < h+m then
        if i < u then decide (i ≠ u-j-1 ∧ i < u-↑((x+s) % j)) else
        if i=u then !r else if i < h+s then r else true
        else g i) : Z)
    let good := fun (v : ℕ → Z) (i : ℕ) =>
      tick (v i) = some (v (i+1)) ∧ (v i).1 ≠ 14 ∧
        ((v i).1 = 10 → (v i).2.2 (v i).2.1 = false) ∧
        (((v i).1 = 3 ∨ (v i).1 = 4) → (v i).2.2 (v i).2.1 = true)
    ∀ (g : ℤ → Bool) (t : ℤ) (j x z m : ℕ), 2 ≤ j → x < j →
    let k := (x+m)/j
    let cost := steps j x z m
    cost+(j+1)*(j*k*(k-1)+2*k*((x+m) % j)) = m*(2*z+2*x+2*m+7) ∧
    ∃ v : ℕ → Z, (∀ s ≤ m, v (steps j x z s) = cut g t j x z m s) ∧
      (∀ i < cost, good v i ∧
        t-j-1 ≤ (v i).2.1 ∧ (v i).2.1 < t+z+2+m) ∧
      ∀ i ≤ cost, ((v i).1 = 8 ↔ ∃ s ≤ m, i = steps j x z s)) := by
  intro T Z a tick r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 steps cut good g t j x z m hj hx k cost
  let e : Env := ⟨T,t-j-1,t+z+2+m-1⟩
  have rules : Rules e.T r := ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩
  let v := path e (point e g r t j x z 0)
  have hv : ∀ i, v (i+1) = (Walk.tick e.T (v i)).getD (v i) := fun i => by unfold v; rw [path]
  have seg : ∀ s ≤ m, v (time j x z s) = point e g r t j x z s ∧
      ∀ i < time j x z s, ∃ l ≤ m, OK e (time j x z l) v i := by
    intro s hs
    induction s with
    | zero =>
      rw [show time j x z 0 = 0 by simp [time]]
      exact ⟨by unfold v; rw [path], by intros; omega⟩
    | succ s ih =>
      obtain ⟨prev,past⟩ := ih (by omega)
      have H := advance (z:=z) (s:=s) rules g t hj hx rfl (by dsimp [e]; omega)
      obtain ⟨next,interval⟩ := H v hv _ prev
      unfold time at *
      rw [Finset.sum_range_succ]
      refine ⟨next, ?_⟩
      intro i hi
      by_cases lt : i < time j x z s
      · exact past i lt
      · exact ⟨s,by omega,interval i (le_of_not_gt lt) hi⟩
  refine ⟨clock hj hx z m, v, ?_, ?_, ?_⟩
  · intro s hs
    change v (time j x z s) = _
    rw [(seg s hs).1]
    dsimp only [point,mid,cut,e]
    congr 2
    funext i
    dsimp only [mid]
    simp only [show (i ≤ t+↑z+2+↑m-1) = (i < t+↑z+2+↑m) by apply propext; omega]
  · intro i hi
    obtain ⟨l,_,st,lower,upper,_,⟨h3,h4,h14⟩,h10⟩ := (seg m le_rfl).2 i hi
    refine ⟨⟨st,h14,fun h => (h10 h).elim,fun h => (h.elim h3 h4).elim⟩,lower,?_⟩
    dsimp only [e] at upper
    omega
  · intro i hi
    constructor
    · intro h
      rcases hi.eq_or_lt with eq | lt
      · exact ⟨m,le_rfl,eq⟩
      obtain ⟨l,hl,ok⟩ := (seg m le_rfl).2 i lt
      exact ⟨l,hl,ok.2.2.2.1 h⟩
    · rintro ⟨s,hs,rfl⟩
      change (v (time j x z s)).1 = 8
      rw [(seg s hs).1]
      rfl
