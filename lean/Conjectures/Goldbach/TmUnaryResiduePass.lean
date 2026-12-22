import Mathlib
namespace AClock
abbrev Z := Fin 18 × ℤ × (ℤ → Bool)
abbrev Mach := Fin 18 → Bool → Option (Bool × Bool × Fin 18)
def tick (T : Mach) (z : Z) : Option Z :=
  (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
def seg (T : Mach) (lo hi : ℤ) (x y : Z) (k : ℕ) : Prop :=
  ∃ w : ℕ → Z, w 0 = x ∧ w k = y ∧ ∀ i : ℕ, i < k →
    tick T (w i) = some (w (i+1)) ∧ lo ≤ (w i).2.1 ∧ (w i).2.1 ≤ hi ∧ (w i).1 ≠ 10 ∧
    (0 < i → (w i).1 ≠ 14) ∧ (w i).1 ≠ 15
def put (f : ℤ → Bool) (x : ℤ) (b : Bool) := fun i => if i = x then b else f i
def mid (f : ℤ → Bool) (x r y : ℤ) := put (put f x false) y (decide (x ≠ r))
def after (b : Bool) (f : ℤ → Bool) (x r y : ℤ) := put (put (mid f x r y) (y+1) false) x b
variable {T : Mach} {l h : ℤ}
theorem append {a b c : Z} {m n : ℕ} (p : seg T l h a b m) (q : seg T l h b c n) (hb : b.1 ≠ 14) :
    seg T l h a c (m+n) := by
  obtain ⟨f,rfl,hf,p⟩ := p
  obtain ⟨g,hg,rfl,q⟩ := q
  refine ⟨fun i => if i < m then f i else g (i-m), ?_, by simp, ?_⟩
  · by_cases hm : m=0
    · subst m;simpa using hg.trans hf.symm
    · simp [Nat.pos_of_ne_zero hm]
  intro j hj
  dsimp only
  by_cases e : j < m
  · rw [ite_eq_left e]
    have r : (if j+1 < m then f (j+1) else g (j+1-m)) = f (j+1) := by
      split
      · rfl
      · rw [show j+1=m by omega, Nat.sub_self, hg,hf]
    rw [r];exact p j e
  · rw [ite_eq_right e, ite_eq_right (show ¬ j+1 < m by omega),show j+1-m=j-m+1 by omega]
    obtain ⟨a,b,c,d,t,u⟩ := q (j-m) (by omega)
    refine ⟨a,b,c,d,fun _ => ?_,u⟩
    by_cases hjm : j=m
    · rw [hjm,Nat.sub_self,hg];exact hb
    exact t (by omega)
theorem step {p : ℤ} {f : ℤ → Bool} {s t : Fin 18} {b r : Bool}
    (ht : T s (f p) = some (b,r,t)) (hl : l ≤ p) (hh : p ≤ h) (hs : s ≠ 10) (hs' : s ≠ 15) :
    seg T l h (s,p,f) (t,p+(if r then 1 else -1),put f p b) 1 := by
  refine ⟨fun i => if i=0 then (s,p,f) else (t,p+(if r then 1 else -1),put f p b),rfl,rfl,?_⟩
  intro j hj
  have : j=0 := by omega
  subst j
  exact ⟨by simp [tick,ht];rfl,hl,hh,hs,fun e => (Nat.lt_irrefl _ e).elim,hs'⟩
def fill (f : ℤ → Bool) (x y : ℤ) (b : Bool) := fun i => if x ≤ i ∧ i ≤ y then b else f i
theorem forward {s : Fin 18} {x y : ℤ} {f : ℤ → Bool} {r w : Bool}
    (ht : T s r = some (w,true,s)) (hs : s ≠ 10) (hz : s ≠ 14) (hz' : s ≠ 15)
    (hl : l ≤ x) (hh : y ≤ h) (hx : x ≤ y) (hf : ∀ i, x ≤ i → i ≤ y-1 → f i = r) :
    seg T l h (s,x,f) (s,y,fill f (x) (y-1) w) (y-x).toNat := by
  refine ⟨fun j => (s,x+j,fill f (x) (x+j-1) w), ?_, ?_, ?_⟩
  · simp only [Nat.cast_zero,add_zero,sub_zero,Prod.mk.injEq,true_and]
    funext i; unfold fill; split <;> first | rfl | omega
  · dsimp only
    rw [show x+((y-x).toNat : ℤ) = y by omega]
  intro j hj
  refine ⟨?_,by dsimp; omega,by dsimp; omega,hs,fun _ => hz,hz'⟩
  have e : fill f (x) (x+j-1) w (x+j) = r := by
    unfold fill; rw [if_neg (by omega)]; exact hf _ (by omega) (by omega)
  simp only [tick,e,ht,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
  refine ⟨by simp; omega, ?_⟩
  funext i; unfold fill; split_ifs <;> first | rfl | omega
theorem back {s : Fin 18} {x y : ℤ} {f : ℤ → Bool} {r w : Bool}
    (ht : T s r = some (w,false,s)) (hs : s ≠ 10) (hz : s ≠ 14) (hz' : s ≠ 15)
    (hl : l ≤ x) (hh : y ≤ h) (hx : x ≤ y) (hf : ∀ i, x+1 ≤ i → i ≤ y → f i = r) :
    seg T l h (s,y,f) (s,x,fill f (x+1) (y) w) (y-x).toNat := by
  refine ⟨fun j => (s,y-j,fill f (y-j+1) (y) w), ?_, ?_, ?_⟩
  · simp only [Nat.cast_zero,add_zero,sub_zero,Prod.mk.injEq,true_and]
    funext i; unfold fill; split <;> first | rfl | omega
  · dsimp only
    rw [show y-((y-x).toNat : ℤ) = x by omega]
  intro j hj
  refine ⟨?_,by dsimp; omega,by dsimp; omega,hs,fun _ => hz,hz'⟩
  have e : fill f (y-j+1) (y) w (y-j) = r := by
    unfold fill; rw [if_neg (by omega)]; exact hf _ (by omega) (by omega)
  simp only [tick,e,ht,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
  refine ⟨by simp; omega, ?_⟩
  funext i; unfold fill; split_ifs <;> first | rfl | omega

theorem branch {p : Prop} [Decidable p] {x y z : Bool} (h : p → x=z) (k : ¬p → y=z) :
    (if p then x else y) = z := by split <;> [apply h; apply k] <;> assumption
end AClock
open AClock
theorem glue (T : AClock.Mach) (b : ℤ) (n j price dt : ℕ) (start target dest : AClock.Z)
    (time : ℕ → ℕ) (middle : ℕ → AClock.Z)
    (ht : ∀ s, 1 ≤ s → s ≤ n-j → time s ≤ price)
    (hp : ∃ z : ℕ → AClock.Z, z 0 = start ∧ z price = target ∧
      (∀ s, 1 ≤ s → s ≤ n-j → z (time s) = middle s) ∧
      ∀ i < price, AClock.tick T (z i) = some (z (i+1)) ∧ b-1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧
        (z i).1 ≠ 10 ∧ (z i).1 ≠ 14 ∧ (z i).1 ≠ 15)
    (hq : ∃ z : ℕ → AClock.Z, z 0 = target ∧ z dt = dest ∧
      ∀ i < dt, AClock.tick T (z i) = some (z (i+1)) ∧ b-1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧
        ((z i).1 = 10 ↔ i = 0) ∧ (z i).1 ≠ 14 ∧ ((z i).1 = 15 → (z i).2.2 (z i).2.1 = true)) :
    ∃ z : ℕ → AClock.Z, z 0 = start ∧ z price = target ∧ z (price+dt) = dest ∧
      (∀ s, 1 ≤ s → s ≤ n-j → z (time s) = middle s) ∧
      ∀ i < price+dt, AClock.tick T (z i) = some (z (i+1)) ∧ b-1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧
        ((z i).1 = 10 ↔ i = price) ∧ (z i).1 ≠ 14 ∧ ((z i).1 = 15 → (z i).2.2 (z i).2.1 = true) := by
  obtain ⟨u,u0,up,um,ua⟩ := hp
  obtain ⟨v,v0,vd,va⟩ := hq
  let z := fun i => if i < price then u i else v (i-price)
  have l (i : ℕ) (hi : i ≤ price) : z i = u i := by
    unfold z; split
    · rfl
    · rw [show i=price by omega,Nat.sub_self,v0,up]
  have r (i : ℕ) (hi : price ≤ i) : z i = v (i-price) := if_neg (by omega)
  refine ⟨z,(l _ (by omega)).trans u0,(l _ le_rfl).trans up,?_,?_,?_⟩
  · rw [r _ (by omega),Nat.add_sub_cancel_left,vd]
  · exact fun s h k => (l _ (ht s h k)).trans (um s h k)
  intro i hi
  by_cases p : i < price
  · rw [l _ p.le,l _ (by omega)]
    obtain ⟨a,c,d,e,f,g⟩ := ua i p
    exact ⟨a,c,d,iff_of_false e (by omega),f,fun h => (g h).elim⟩
  · rw [r _ (by omega),r _ (by omega),show i+1-price=i-price+1 by omega]
    obtain ⟨a,c,d,e,f,g⟩ := va (i-price) (by omega)
    exact ⟨a,c,d,e.trans (by omega),f,g⟩
theorem unaryTail (T : AClock.Mach) (r : Bool)
    (h10 : T 10 false = some (false,false,13))
    (h13 : T 13 true = some (true,true,9))
    (k13 : T 13 false = some (false,false,5))
    (h9 : T 9 false = some (true,true,15))
    (h15 : T 15 true = some (true,true,2))
    (h2 : T 2 true = some (!r,true,3))
    (b : ℤ) (f : ℤ → Bool) (n j y : ℕ) (hj : 2 ≤ j) (hn : j < n) (hy : y < j) :
    let block := fun (g : ℤ → Bool) i => if b ≤ i ∧ i ≤ b+n then g i else f i
    let strip := fun l v : ℕ => block (fun i => decide (i < b+↑(l-v) ∨ b+l ≤ i))
    let start := fun l v : ℕ =>
      if v=0 then ((3,b+l+1,block (fun i => if i=b+l then !r else true)) : Z)
      else ((5,b+l-3,strip l v) : Z)
    let cut := ((10,b+j-1,strip j y) : Z)
    let dt := if y=0 then 0 else if y=1 then 5 else 2
    let dest := if y=0 then cut else if y=1 then start (j+1) 0 else start j y
    ∃ z : ℕ → AClock.Z, z 0 = cut ∧ z dt = dest ∧
      ∀ i < dt, AClock.tick T (z i) = some (z (i+1)) ∧
        b-1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧
        ((z i).1 = 10 ↔ i = 0) ∧ (z i).1 ≠ 14 ∧
        ((z i).1 = 15 → (z i).2.2 (z i).2.1 = true) := by
  intro block strip start cut dt dest
  have stay (s t : Fin 18) (i : ℤ) (d : Bool) (g : ℤ → Bool)
      (H : T s (g i) = some (g i,d,t)) :
      AClock.tick T (s,i,g) = some (t,i+(if d then 1 else -1),g) := by
    simp only [AClock.tick,H,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
    funext k
    split <;> simp_all only
  unfold dt dest
  by_cases h : y=0
  · rw [if_pos h,if_pos h]
    exact ⟨fun _ => cut,rfl,rfl,by intro i hi;omega⟩
  rw [if_neg h,if_neg h]
  have e : strip j y (b+j-1) = false := by
    simp [strip,block,show b ≤ b+j-1 by omega,show b+j-1 ≤ b+n by omega];omega
  have s : AClock.tick T cut = some (13,b+j-2,strip j y) := by
    unfold cut
    convert stay 10 13 (b+j-1) false (strip j y) (by rw [e];exact h10) using 1
    simp <;> omega
  by_cases k : y=1
  · rw [if_pos k,if_pos k]
    have v : strip j y (b+j-2) = true := by
      simp [strip,block,show b ≤ b+j-2 by omega,show b+j-2 ≤ b+n by omega];omega
    let g := block (fun _ => true)
    have u (i : ℤ) (a : b ≤ i) (c : i ≤ b+n) : g i = true := by simp [g,block,a,c]
    have w : AClock.tick T (9,b+j-1,strip j y) = some (15,b+j,g) := by
      simp only [AClock.tick,e,h9,Option.map_some,Option.some.injEq,Prod.mk.injEq,ite_true,true_and]
      refine ⟨by omega,?_⟩
      funext i
      simp only [g,block,strip]
      split_ifs <;> first | rfl | omega | (simp;omega)
    have p : AClock.tick T (2,b+(↑(j+1:ℕ)),g) = some (start (j+1) 0) := by
      have t := u (b+(↑(j+1:ℕ))) (by omega) (by omega)
      simp only [AClock.tick,t,h2,Option.map_some,start,Option.some.injEq,Prod.mk.injEq,ite_true,true_and]
      funext i
      simp only [g,block]
      split_ifs <;> first | rfl | omega
    refine ⟨fun i => if i=0 then (10,b+j-1,strip j y) else if i=1 then (13,b+j-2,strip j y) else
      if i=2 then (9,b+j-1,strip j y) else if i=3 then (15,b+j,g) else
      if i=4 then (2,b+(↑(j+1:ℕ)),g) else start (j+1) 0,rfl,rfl,?_⟩
    intro i hi
    interval_cases i <;> simp only [Nat.reduceAdd,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,show (4:ℕ) ≠ 0 by decide,show (4:ℕ) ≠ 1 by decide,show (4:ℕ) ≠ 2 by decide,show (4:ℕ) ≠ 3 by decide,show (5:ℕ) ≠ 0 by decide,show (5:ℕ) ≠ 1 by decide,show (5:ℕ) ≠ 2 by decide,show (5:ℕ) ≠ 3 by decide,show (5:ℕ) ≠ 4 by decide,ite_true,ite_false] <;>
      refine ⟨?_,by omega,by omega,by decide,by decide,fun h => by first | omega | exact u _ (by omega) (by omega)⟩
    · exact s
    · convert stay 13 9 (b+j-2) true (strip j y) (by rw [v];exact h13) using 1
      simp <;> omega
    · exact w
    · simpa [add_assoc] using stay 15 2 (b+j) true g (by rw [u _ (by omega) (by omega)];exact h15)
    · exact p
  rw [if_neg k,if_neg k]
  have v : strip j y (b+j-2) = false := by
    simp [strip,block,show b ≤ b+j-2 by omega,show b+j-2 ≤ b+n by omega];omega
  refine ⟨fun i => if i=0 then (10,b+j-1,strip j y) else if i=1 then (13,b+j-2,strip j y) else
    start j y,rfl,rfl,?_⟩
  intro i hi
  interval_cases i <;> simp only [Nat.reduceAdd,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,show (4:ℕ) ≠ 0 by decide,show (4:ℕ) ≠ 1 by decide,show (4:ℕ) ≠ 2 by decide,show (4:ℕ) ≠ 3 by decide,show (5:ℕ) ≠ 0 by decide,show (5:ℕ) ≠ 1 by decide,show (5:ℕ) ≠ 2 by decide,show (5:ℕ) ≠ 3 by decide,show (5:ℕ) ≠ 4 by decide,ite_true,ite_false] <;>
    refine ⟨?_,by omega,by omega,by decide,by decide,fun h => by omega⟩
  · exact s
  · unfold start;rw [if_neg h]
    convert stay 13 5 (b+j-2) false (strip j y) (by rw [v];exact k13) using 1
    simp <;> omega

theorem Conjectures.Goldbach.TmUnaryResiduePass : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (b r : Bool) (s : Fin 18) => some (b,r,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
    ∀ r : Bool,
    T 3 true = a true false 11 → T 8 true = a true false 11 →
    T 8 false = a false false 0 → T 11 r = a false false 11 →
    T 11 (!r) = a true false 5 → T 5 false = a false false 5 →
    T 5 true = a false false 12 → T 12 false = a false true 1 →
    T 12 true = a true true 6 → T 6 false = a false true 6 →
    T 6 true = a (!r) true 7 → T 1 false = a true true 1 →
    T 1 true = a (!r) true 7 → T 7 false = a r true 7 →
    T 7 true = a r true 8 → T 0 r = a true false 0 →
    T 0 (!r) = a true false 10 → T 10 false = a false false 13 →
    T 13 true = a true true 9 → T 13 false = a false false 5 →
    T 9 false = a true true 15 → T 15 true = a true true 2 →
    T 2 true = a (!r) true 3 →
    ∀ (b : ℤ) (f : ℤ → Bool) (n j x : ℕ),
    2 ≤ j → j < n → x < j → x ≠ 1 → f (b-1) = false → f (b+n+1) = false →
    let block := fun (g : ℤ → Bool) i => if b ≤ i ∧ i ≤ b+n then g i else f i
    let strip := fun l v : ℕ => block (fun i => decide (i < b+↑(l-v) ∨ b+l ≤ i))
    let start := fun l v : ℕ =>
      if v=0 then ((3,b+l+1,block (fun i => if i=b+l then !r else true)) : Z)
      else ((5,b+l-3,strip l v) : Z)
    let v := fun s : ℕ => (x+s) % j
    let time := fun s : ℕ =>
      (∑ i ∈ Finset.range s, (2*i+2*v i+7)) - (if x=0 then 0 else 4)
    let mid := fun s : ℕ => block (fun i =>
      if i < b+j then decide (i < b+↑(j-v s)) else
      if i = b+j then !r else if i ≤ b+j+s then r else true)
    let y := v (n-j)
    let cut := ((10,b+j-1,strip j y) : Z)
    let price := time (n-j)+(n-j)+2
    let total := price + (if y=0 then 0 else if y=1 then 5 else 2)
    let dst := if y=0 then cut else if y=1 then start (j+1) 0 else start j y
    4 ≤ total ∧ ∃ z : ℕ → Z, z 0 = start j x ∧ z price = cut ∧ z total = dst ∧
      (∀ s, 1 ≤ s → s ≤ n-j → z (time s) = (8,b+j+s+1,mid s)) ∧
      ∀ i < total, tick (z i) = some (z (i+1)) ∧
        b-1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧
        ((z i).1 = 10 ↔ i = price) ∧ (z i).1 ≠ 14 ∧
        ((z i).1 = 15 → (z i).2.2 (z i).2.1 = true)) := by
  intro T Z a tick r a3 a8 b8 a11 b11 a5 b5 a12 b12 a6 b6 a1 b1 a7 b7 a0 b0 a10 a13 b13 a9 a15 a2 b f n j x hj hn hx h1 hf he block strip start v time middle y cut price total dst
  have hv (s : ℕ) : v s < j := Nat.mod_lt _ (by omega)
  have vs (s : ℕ) : v (s+1) = if v s+1=j then 0 else v s+1 := by
    have h := hv s
    have eq : v (s+1) = (v s + 1) % j := by
      unfold v
      rw [Nat.mod_add_mod,Nat.add_assoc]
    rw [eq]
    split
    · rename_i ha
      rw [ha,Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  let phase := fun s u : ℕ => block (fun i => decide (i < b+↑(j-u) ∨ i = b+j ∨ b+j+s < i))
  have left (s : ℕ) (hs : s < n-j) (c : Fin 18) (c10 : c ≠ 10) (c15 : c ≠ 15)
      (rule : T c true = a true false 11) :
      seg T (b-1) (b+n+1) (c,b+j+s+1,middle s) (5,b+j-1,phase s (v s)) (s+2) := by
    have lv := hv s
    have t : middle s (b+j+s+1) = true := by
      dsimp only [middle,block]
      simp [show b ≤ b+j+s+1 by omega,show b+j+s+1 ≤ b+n by omega,
        show ¬b+j+s+1 < b+j by omega,show b+j+s+1 ≠ b+j by omega]
    have z := step (T:=T) (f:=middle s) (p:=b+j+s+1) (s:=c) (t:=11) (r:=false) (b:=true)
      (l:=b-1) (h:=b+n+1) (by rw [t]; exact rule) (by omega) (by omega) c10 c15
    have e1 : put (middle s) (b+j+s+1) true = middle s := by
      funext i; unfold put;split <;> first | rfl | subst i; exact t.symm
    rw [e1,show b+j+s+1+(if false = true then (1:ℤ) else -1) = b+j+s by simp] at z
    have z1 := back (T:=T) (f:=middle s) (x:=b+j) (y:=b+j+s) (l:=b-1) (h:=b+n+1) a11
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i h h'
        dsimp only [middle,block]
        rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left h'])
    let g := fill (middle s) (b+j+1) (b+j+s) false
    have r1 : g (b+j) = !r := by
      dsimp only [g,fill,middle,block]
      rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left rfl]
    have z2 := step (T:=T) (f:=g) (p:=b+j) (s:=11) (t:=5) (r:=false) (b:=true)
      (l:=b-1) (h:=b+n+1) (by rw [r1];exact b11) (by omega) (by omega) (by decide) (by decide)
    have e2 : put g (b+j) true = phase s (v s) := by
      funext i
      dsimp only [put,g,fill,middle,block,phase]
      split_ifs <;> first | rfl | omega | (symm;rw [decide_eq_true_eq];omega) |
        (symm;rw [decide_eq_false_iff_not];omega) | (congr 1; ext;omega)
    rw [e2] at z2
    have chain := AClock.append (AClock.append z z1 (by dsimp only;decide)) z2 (by dsimp only;decide)
    convert chain using 1 <;> first | rfl | omega
  have centre (s u : ℕ) (hs : s < n-j) (hu : u ≤ v s) :
      seg T (b-1) (b+n+1) (5,b+j-1-u,phase s (v s))
        (6,b+j,phase s (v (s+1))) (2*v s+3-u) ∨
      seg T (b-1) (b+n+1) (5,b+j-1-u,phase s (v s))
        (1,b+j,phase s (v (s+1))) (2*v s+3-u) := by
    have lv := hv s
    let p := b+j-1-v s
    have z := back (T:=T) (f:=phase s (v s)) (x:=p) (y:=b+j-1-u) (l:=b-1) (h:=b+n+1)
      a5 (by decide) (by decide) (by decide) (by unfold p;omega) (by omega) (by unfold p;omega) (by
        intro i hi hi'
        unfold p at hi
        dsimp only [phase,block]
        rw [ite_eq_left (by omega),decide_eq_false_iff_not]
        omega)
    have same : fill (phase s (v s)) (p+1) (b+j-1-u) false = phase s (v s) := by
      funext i
      unfold fill
      split
      · symm
        unfold p at *; dsimp only [phase,block]
        rw [ite_eq_left (by omega),decide_eq_false_iff_not]
        omega
      · rfl
    rw [same] at z
    have ep : phase s (v s) p = true := by
      dsimp only [phase,block,p]
      rw [ite_eq_left (by omega),decide_eq_true_eq]
      omega
    have z1 := step (T:=T) (f:=phase s (v s)) (p:=p) (s:=5) (t:=12) (r:=false) (b:=false)
      (l:=b-1) (h:=b+n+1) (by rw [ep];exact b5) (by unfold p;omega) (by unfold p;omega) (by decide) (by decide)
    have e1 : put (phase s (v s)) p false = phase s (v s+1) := by
      funext i
      dsimp only [put,p,phase,block]
      split_ifs <;> first | rfl | omega | (symm;rw [decide_eq_false_iff_not];omega) |
        (apply decide_eq_decide.mpr;omega)
    rw [e1,show p+(if false=true then (1:ℤ) else -1)=p-1 by rfl] at z1
    let c : Fin 18 := if v s+1=j then 1 else 6
    let w : Bool := decide (v s+1=j)
    let d : Bool := phase s (v s+1) (p-1)
    have rc : T 12 d = some (d,true,c) ∧ T c false = some (w,true,c) ∧
        (c = 6 ∨ c = 1) := by
      unfold c w d
      by_cases e : v s+1=j
      · have ep' : p-1=b-1 := by unfold p;omega
        have e' : phase s (v s+1) (b-1) = false := by simp [phase,block,hf]
        rw [ep',e',ite_eq_left e,decide_eq_true e]
        exact ⟨a12,a1,Or.inr rfl⟩
      · have e' : phase s (v s+1) (p-1) = true := by
          dsimp only [phase,block,p]
          rw [ite_eq_left (by omega),decide_eq_true_eq];omega
        rw [ite_eq_right e,decide_eq_false e,e']
        exact ⟨b12,a6,Or.inl rfl⟩
    have z2 := step (T:=T) (f:=phase s (v s+1)) (p:=p-1) (s:=12) (t:=c) (r:=true) (b:=d)
      (l:=b-1) (h:=b+n+1) rc.1 (by unfold p;omega) (by unfold p;omega) (by decide) (by decide)
    have e2 : put (phase s (v s+1)) (p-1) d = phase s (v s+1) := by
      funext i; unfold put; split <;> first | rfl | subst i;rfl
    rw [e2,show p-1+(if true=true then (1:ℤ) else -1)=p by simp] at z2
    have z3 := forward (T:=T) (f:=phase s (v s+1)) (x:=p) (y:=b+j) (l:=b-1) (h:=b+n+1)
      rc.2.1 (by unfold c;split <;> decide) (by unfold c;split <;> decide) (by unfold c;split <;> decide)
      (by unfold p;omega) (by omega) (by unfold p;omega) (by
        intro i hi hi'
        unfold p at hi
        dsimp only [phase,block]
        rw [ite_eq_left (by omega),decide_eq_false_iff_not]; omega)
    have e3 : fill (phase s (v s+1)) p (b+j-1) w = phase s (v (s+1)) := by
      funext i
      rw [vs]
      dsimp only [fill,p,phase,block,w]
      split_ifs <;> first | rfl | omega | (apply decide_eq_decide.mpr;omega)
    rw [e3] at z3
    have chain := AClock.append (AClock.append (AClock.append z z1 (by dsimp only;decide)) z2 (by dsimp only;decide)) z3
      (by dsimp only;unfold c;split <;> decide)
    have t : (b+j-1-u-p).toNat+1+1+(b+j-p).toNat = 2*v s+3-u := by unfold p;omega
    rw [t] at chain
    rcases rc.2.2 with e|e
    · left; rwa [e] at chain
    · right; rwa [e] at chain
  have right (s : ℕ) (hs : s < n-j) (c : Fin 18) (hc : c = 6 ∨ c = 1) :
      seg T (b-1) (b+n+1) (c,b+j,phase s (v (s+1)))
        (8,b+j+↑(s+1:ℕ)+1,middle (s+1)) (s+2) := by
    let g := phase s (v (s+1))
    have lv := hv (s+1)
    have e : g (b+j) = true := by
      dsimp only [g,phase,block]
      rw [ite_eq_left (by omega),decide_eq_true_eq];omega
    have z := step (T:=T) (f:=g) (p:=b+j) (s:=c) (t:=7) (r:=true) (b:=!r)
      (l:=b-1) (h:=b+n+1) (by rw [e];rcases hc with rfl|rfl;exact b6;exact b1)
      (by omega) (by omega) (by rcases hc with rfl|rfl <;> decide) (by rcases hc with rfl|rfl <;> decide)
    let h := put g (b+j) (!r)
    have z1 := forward (T:=T) (f:=h) (x:=b+j+1) (y:=b+j+s+1) (l:=b-1) (h:=b+n+1)
      a7 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i hi hi'
        dsimp only [h,put,g,phase,block]
        rw [ite_eq_right (by omega),ite_eq_left (by omega),decide_eq_false_iff_not];omega)
    let u := fill h (b+j+1) (b+j+s+1-1) r
    have eu : u (b+j+s+1) = true := by
      dsimp only [u,fill,h,put,g,phase,block]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),decide_eq_true_eq];omega
    have z2 := step (T:=T) (f:=u) (p:=b+j+s+1) (s:=7) (t:=8) (r:=true) (b:=r)
      (l:=b-1) (h:=b+n+1) (by rw [eu];exact b7) (by omega) (by omega) (by decide) (by decide)
    have tape : put u (b+j+s+1) r = middle (s+1) := by
      funext i
      dsimp only [put,u,fill,h,g,phase,block,middle]
      split_ifs <;> first | rfl | omega | (apply decide_eq_decide.mpr;omega) |
        (rw [decide_eq_true_eq];omega) | (rw [decide_eq_false_iff_not];omega)
    rw [tape] at z2
    have chain := AClock.append (AClock.append z z1 (by dsimp only;decide)) z2 (by dsimp only;decide)
    rw [show b+j+↑(s+1:ℕ)+1 = b+j+s+1+1 by omega]
    convert chain using 1 <;> first | rfl | omega
  have lap (s : ℕ) (hs : s < n-j) : seg T (b-1) (b+n+1)
      (if s=0 then start j x else (8,b+j+s+1,middle s)) (8,b+j+↑(s+1:ℕ)+1,middle (s+1))
      (2*s+2*v s+7-(if s=0 ∧ x≠0 then 4 else 0)) := by
    have rest (u : ℕ) (hu : u ≤ v s) : seg T (b-1) (b+n+1)
        (5,b+j-1-u,phase s (v s)) (8,b+j+↑(s+1:ℕ)+1,middle (s+1)) (2*v s+3-u+(s+2)) := by
      rcases centre s u hs hu with t|t
      · exact AClock.append t (right s hs 6 (Or.inl rfl)) (by dsimp only;decide)
      · exact AClock.append t (right s hs 1 (Or.inr rfl)) (by dsimp only;decide)
    have regular (c : Fin 18) (c10 : c ≠ 10) (c15 : c ≠ 15) (r0 : T c true = a true false 11) :
        seg T (b-1) (b+n+1) (c,b+j+s+1,middle s) (8,b+j+↑(s+1:ℕ)+1,middle (s+1))
          (2*s+2*v s+7) := by
      have t := rest 0 (Nat.zero_le _)
      rw [Nat.cast_zero,sub_zero] at t
      have u := AClock.append (left s hs c c10 c15 r0) t (by dsimp only;decide)
      convert u using 1 <;> omega
    by_cases e : s = 0
    · subst s
      have v0 : v 0 = x := by simp [v,Nat.mod_eq_of_lt hx]
      rw [ite_eq_left rfl]
      by_cases z : x = 0
      · have e : start j x = ((3,b+j+(0:ℕ)+1,middle 0) : AClock.Z) := by
          simp only [start,z,ite_true,middle,v0,Nat.sub_zero,Nat.cast_zero,add_zero]
          congr 2
          funext i
          dsimp only [block]
          split_ifs <;> first | rfl | omega | (symm;rw [decide_eq_true_eq];omega)
        rw [e,ite_eq_right (by simp [z]),Nat.sub_zero]
        exact regular 3 (by decide) (by decide) a3
      · have t := rest 2 (by omega)
        have e : start j x = ((5,b+j-1-(2:ℕ),phase 0 (v 0)) : AClock.Z) := by
          rw [show b+j-1-(2:ℕ) = b+j-3 by omega]
          unfold start
          rw [ite_eq_right z]
          congr 2
          funext i
          dsimp only [phase,strip,block,v0]
          split <;> first | rfl | (apply decide_eq_decide.mpr;omega)
        rw [e,ite_eq_left (And.intro rfl z)]
        convert t using 1 <;> omega
    · rw [ite_eq_right e,ite_eq_right (by simp [e]),Nat.sub_zero]
      exact regular 8 (by decide) (by decide) a8
  have finish (hv : v (n-j) < j) :
      AClock.seg T (b-1) (b+n+1) (8,b+j+((n-j:ℕ):ℤ)+1,middle (n-j)) (10,b+j-1,(strip j y)) ((n-j)+2) := by
    have e0 : (middle (n-j)) (b+n+1) = false := by
      simp only [middle, block, ite_true]
      repeat' first | (with_reducible rfl) | (apply decide_eq_decide.mpr; omega) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
    have z0 := step (T:=T) (f:=middle (n-j)) (l:=b-1) (h:=b+n+1) (p:=b+n+1) (s:=8) (b:=false) (r:=false) (t:=0) (by rw [e0]; exact b8) (by omega) (by omega) (by decide) (by decide)
    rw [show (b+n+1) + (if false = true then (1:ℤ) else -1) = b+n by simp <;> omega] at z0
    clear e0
    let g1 := put (middle (n-j)) (b+n+1) (false)
    have z1 := back (T:=T) (f:=g1) (l:=b-1) (h:=b+n+1) (x:=b+j) (y:=b+n) a0 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
      intro i hi hj'
      unfold g1 put; rw [ite_eq_right (by omega)]
      simp only [middle, block, ite_true]
      repeat' first | (with_reducible rfl) | (apply decide_eq_decide.mpr; omega) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption)
    let g2 := fill (g1) (b+j+1) (b+n) (true)
    have e2 : (g2) (b+j) = (!r) := by
      unfold g2 fill; rw [ite_eq_right (by omega)]
      unfold g1 put; rw [ite_eq_right (by omega)]
      simp only [middle, block, ite_true]
      repeat' first | (with_reducible rfl) | (apply decide_eq_decide.mpr; omega) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
    have z2 := step (T:=T) (f:=g2) (l:=b-1) (h:=b+n+1) (p:=b+j) (s:=0) (b:=true) (r:=false) (t:=10) (by rw [e2]; exact b0) (by omega) (by omega) (by decide) (by decide)
    rw [show (b+j) + (if false = true then (1:ℤ) else -1) = b+j-1 by simp <;> omega] at z2
    clear e2
    let g3 := put (g2) (b+j) (true)
    have chain := (append (append z0 z1 (by dsimp only; decide)) z2 (by dsimp only; decide))
    have tape : g3 = (strip j y) := by
      funext i
      dsimp only [g3, g2, g1,put,fill,middle,block,strip,y]
      try simp only [decide_eq_decide]
      try simp only [ite_true]
      repeat' first | (with_reducible rfl) | (apply decide_eq_decide.mpr; omega) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
    rw [← tape]

    rw [show b+↑j+↑(n-j:ℕ)+1 = b+↑n+1 by omega]
    convert chain using 1 <;> first | rfl | omega
  have inc (s : ℕ) (hs : 1 ≤ s) : time (s+1) = time s + (2*s+2*v s+7) := by
    have gb : 7 ≤ ∑ i ∈ Finset.range s, (2*i+2*v i+7) := by
      cases s with
      | zero => omega
      | succ j => rw [Finset.sum_range_succ]; omega
    unfold time
    rw [Finset.sum_range_succ]
    split <;> omega
  have prefixSeg (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n-j) :
      seg T (b-1) (b+n+1) (start j x) (8,b+j+s+1,middle s) (time s) := by
    induction s, hs using Nat.le_induction with
    | base =>
      have l := lap 0 (by omega)
      unfold time
      by_cases xx : x = 0 <;> simpa [xx,Finset.sum_range_one] using l
    | succ s hs ih =>
      have l := lap s (by omega)
      rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.sub_zero] at l
      rw [inc s hs]
      exact AClock.append (ih (by omega)) l (by change (8 : Fin 18) ≠ 14;decide)
  have allSeg := AClock.append (prefixSeg (n-j) (by omega) le_rfl) (finish (hv _)) (by change (8 : Fin 18) ≠ 14;decide)
  rw [← Nat.add_assoc] at allSeg
  have ht : ∀ s, 1 ≤ s → s ≤ n-j → time s ≤ price := by
    intro s hs hsn
    unfold price
    have aux (d : ℕ) (h : s ≤ d) : time s ≤ time d := by
      induction d,h using Nat.le_induction with
      | base => exact le_rfl
      | succ d hd ih =>
        rw [inc d (by omega)]
        omega
    have := aux _ hsn
    omega
  have hp : ∃ z : ℕ → AClock.Z, z 0 = start j x ∧ z price = cut ∧
      (∀ s, 1 ≤ s → s ≤ n-j → z (time s) = (8,b+j+s+1,middle s)) ∧
      ∀ i < price, AClock.tick T (z i) = some (z (i+1)) ∧ b-1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧
        (z i).1 ≠ 10 ∧ (0 < i → (z i).1 ≠ 14) ∧ (z i).1 ≠ 15 := by
    obtain ⟨z,hz,hd,htz⟩ := allSeg
    refine ⟨z,hz,hd,?_,htz⟩
    intro s hs hsn
    obtain ⟨w,hy,hy',hu'⟩ := prefixSeg s hs hsn
    have bound := ht s hs hsn
    unfold price at bound
    have same (i : ℕ) (hi : i ≤ time s) : z i = w i := by
      induction i with
      | zero => exact hz.trans hy.symm
      | succ i ih =>
        have j1 := (htz i (by omega)).1
        rw [ih (by omega)] at j1
        exact Option.some.inj (j1.symm.trans (hu' i (by omega)).1)
    exact (same _ le_rfl).trans hy'
  have vtime := ht 1 (by omega) (by omega)
  have htime : 4 ≤ time 1 := by unfold time;rw [Finset.sum_range_one, show v 0 = x by simp [v,Nat.mod_eq_of_lt hx]];split <;> omega
  refine ⟨by unfold total;omega, ?_⟩
  refine glue T b n j price (if y=0 then 0 else if y=1 then 5 else 2) (start j x) cut dst
    time (fun s => (8,b+j+s+1,middle s)) ht ?_ ?_
  · obtain ⟨z,za,zb,zc,zd⟩ := hp
    refine ⟨z,za,zb,zc,?_⟩
    intro i hi
    obtain ⟨u,v,w,q,e,g⟩ := zd i hi
    refine ⟨u,v,w,q,?_,g⟩
    by_cases iz : i = 0
    · rw [iz,za]
      unfold start
      split <;> simp
    exact e (Nat.pos_of_ne_zero iz)
  · exact unaryTail T r a10 a13 b13 a9 a15 a2 b f n j y hj hn (Nat.mod_lt _ (by omega))
