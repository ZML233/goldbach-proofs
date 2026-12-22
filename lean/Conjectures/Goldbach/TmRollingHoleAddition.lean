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
    (0 < i → (w i).1 ≠ 3) ∧ (w i).1 ≠ 13
def put (f : ℤ → Bool) (x : ℤ) (b : Bool) := fun i => if i = x then b else f i
def mid (f : ℤ → Bool) (x r y : ℤ) := put (put f x false) y (decide (x ≠ r))
def after (b : Bool) (f : ℤ → Bool) (x r y : ℤ) := put (put (mid f x r y) (y+1) false) x b
variable {T : Mach} {l h : ℤ}
theorem append {a b c : Z} {m n : ℕ} (p : seg T l h a b m) (q : seg T l h b c n) (hb : b.1 ≠ 3) :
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
    (ht : T s (f p) = some (b,r,t)) (hl : l ≤ p) (hh : p ≤ h) (hs : s ≠ 10) (hs' : s ≠ 13) :
    seg T l h (s,p,f) (t,p+(if r then 1 else -1),put f p b) 1 := by
  refine ⟨fun i => if i=0 then (s,p,f) else (t,p+(if r then 1 else -1),put f p b),rfl,rfl,?_⟩
  intro j hj
  have : j=0 := by omega
  subst j
  exact ⟨by simp [tick,ht];rfl,hl,hh,hs,fun e => (Nat.lt_irrefl _ e).elim,hs'⟩
def fill (f : ℤ → Bool) (x y : ℤ) (b : Bool) := fun i => if x ≤ i ∧ i ≤ y then b else f i
theorem forward {s : Fin 18} {x y : ℤ} {f : ℤ → Bool} {r w : Bool}
    (ht : T s r = some (w,true,s)) (hs : s ≠ 10) (hz : s ≠ 3) (hz' : s ≠ 13)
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
    (ht : T s r = some (w,false,s)) (hs : s ≠ 10) (hz : s ≠ 3) (hz' : s ≠ 13)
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
theorem rollTail (T : AClock.Mach) (r : Bool)
    (h10 : T 10 false = some (false,true,9))
    (h10t : T 10 true = some (true,false,13))
    (h13 : T 13 true = some (true,true,9))
    (h9 : T 9 true = some (true,true,2))
    (h2 : T 2 true = some (!r,true,3))
    (b : ℤ) (f : ℤ → Bool) (n j x : ℕ) (hj : 2 ≤ j) (hn : j < n) (hx : x < j) :
    let block := fun (g : ℤ → Bool) i => if b ≤ i ∧ i ≤ b+n then g i else f i
    let mark := fun l y : ℕ => block (fun i => if i = b+l then !r else decide (i ≠ b+y))
    let entry := fun l y : ℕ => ((3,b+l+1,mark l y) : AClock.Z)
    let endTape := block (fun i => decide (i ≠ b+x))
    let stop := ((13,b+j-2,block (fun i => decide (i ≠ b+j-2))) : AClock.Z)
    let dt := if x+1=j then 3 else if x+2=j then 1 else 4
    let dest := if x+1=j then entry (j+1) x else if x+2=j then stop else entry j x
    ∃ z : ℕ → AClock.Z, z 0 = (10,b+j-1,endTape) ∧ z dt = dest ∧
      ∀ i < dt, AClock.tick T (z i) = some (z (i+1)) ∧
        b-1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧
        ((z i).1 = 10 ↔ i = 0) ∧ (z i).1 ≠ 3 ∧
        ((z i).1 = 13 → (z i).2.2 (z i).2.1 = true) := by
  intro block mark entry endTape stop dt dest
  have read (i : ℤ) (hi : b ≤ i) (hi' : i ≤ b+n) : endTape i = decide (i ≠ b+x) := by
    simp [endTape,block,hi,hi']
  have stay (s t : Fin 18) (i : ℤ) (d : Bool)
      (H : T s (endTape i) = some (endTape i,d,t)) :
      AClock.tick T (s,i,endTape) = some (t,i+(if d then 1 else -1),endTape) := by
    simp only [AClock.tick,H,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
    funext k
    split <;> simp_all only
  have finish (l : ℕ) (hl : j ≤ l) (hl' : l ≤ n) :
      AClock.tick T (2,b+l,endTape) = some (entry l x) := by
    have e : endTape (b+l) = true := by rw [read _ (by omega) (by omega)];simp;omega
    simp only [AClock.tick,e,h2,Option.map_some,entry,Option.some.injEq,Prod.mk.injEq,ite_true,true_and]
    funext i
    dsimp only [mark,endTape,block]
    split_ifs <;> first | rfl | omega
  have ej : endTape (b+j) = true := by rw [read _ (by omega) (by omega)];simp;omega
  have a := read (b+j-1) (by omega) (by omega)
  have c := read (b+j-2) (by omega) (by omega)
  by_cases h : x+1=j
  · have e : endTape (b+j-1) = false := by rw [a];simp;omega
    unfold dt dest
    rw [if_pos h,if_pos h]
    refine ⟨fun i => if i=0 then (10,b+j-1,endTape) else if i=1 then (9,b+j,endTape) else
      if i=2 then (2,b+(↑(j+1:ℕ)),endTape) else entry (j+1) x,rfl,rfl,?_⟩
    intro i hi
    interval_cases i <;> simp only [Nat.reduceAdd,ite_true,ite_false,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,show (4:ℕ) ≠ 0 by decide,show (4:ℕ) ≠ 1 by decide,show (4:ℕ) ≠ 2 by decide,show (4:ℕ) ≠ 3 by decide,not_false_eq_true] <;>
      refine ⟨?_,by omega,by omega,by decide,by decide,fun h => by omega⟩
    · simpa using stay 10 9 (b+j-1) true (by rw [e];exact h10)
    · simpa [add_assoc] using stay 9 2 (b+j) true (by rw [ej];exact h9)
    · exact finish _ (by omega) (by omega)
  have e : endTape (b+j-1) = true := by rw [a];simp;omega
  have s : AClock.tick T (10,b+j-1,endTape) = some (13,b+j-2,endTape) := by
    convert stay 10 13 (b+j-1) false (by rw [e];exact h10t) using 1
    simp <;> omega
  unfold dt dest
  rw [if_neg h,if_neg h]
  by_cases k : x+2=j
  · rw [if_pos k,if_pos k]
    have eq : stop = (13,b+j-2,endTape) := by
      unfold stop endTape
      rw [show b+(x:ℤ)=b+j-2 by omega]
    rw [eq]
    refine ⟨fun i => if i=0 then (10,b+j-1,endTape) else (13,b+j-2,endTape),rfl,rfl,?_⟩
    intro i hi
    have : i=0 := by omega
    subst i
    exact ⟨s,by dsimp;omega,by dsimp;omega,by change ((10 : Fin 18) = 10 ↔ (0 : ℕ) = 0);decide,by change (10 : Fin 18) ≠ 3;decide,fun h => by change (10 : Fin 18) = 13 at h;contradiction⟩
  rw [if_neg k,if_neg k]
  have v : endTape (b+j-2) = true := by rw [c];simp;omega
  refine ⟨fun i => if i=0 then (10,b+j-1,endTape) else if i=1 then (13,b+j-2,endTape) else
    if i=2 then (9,b+j-1,endTape) else if i=3 then (2,b+j,endTape) else entry j x,rfl,rfl,?_⟩
  intro i hi
  interval_cases i <;> simp only [Nat.reduceAdd,ite_true,ite_false,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,show (4:ℕ) ≠ 0 by decide,show (4:ℕ) ≠ 1 by decide,show (4:ℕ) ≠ 2 by decide,show (4:ℕ) ≠ 3 by decide,not_false_eq_true] <;>
    refine ⟨?_,by omega,by omega,by decide,by decide,fun h => by first | exact v | omega⟩
  · exact s
  · convert stay 13 9 (b+j-2) true (by rw [v];exact h13) using 1
    simp <;> omega
  · simpa using stay 9 2 (b+j-1) true (by rw [e];exact h9)
  · exact finish j le_rfl (by omega)

theorem glue (T : AClock.Mach) (b : ℤ) (n j price dt : ℕ) (start target dest : AClock.Z)
    (time : ℕ → ℕ) (middle : ℕ → AClock.Z)
    (ht : ∀ s, 1 ≤ s → s ≤ n-j → time s ≤ price)
    (hp : ∃ z : ℕ → AClock.Z, z 0 = start ∧ z price = target ∧
      (∀ s, 1 ≤ s → s ≤ n-j → z (time s) = middle s) ∧
      ∀ i < price, AClock.tick T (z i) = some (z (i+1)) ∧ b-1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧
        (z i).1 ≠ 10 ∧ (0 < i → (z i).1 ≠ 3) ∧ (z i).1 ≠ 13)
    (hq : ∃ z : ℕ → AClock.Z, z 0 = target ∧ z dt = dest ∧
      ∀ i < dt, AClock.tick T (z i) = some (z (i+1)) ∧ b-1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧
        ((z i).1 = 10 ↔ i = 0) ∧ (z i).1 ≠ 3 ∧ ((z i).1 = 13 → (z i).2.2 (z i).2.1 = true)) :
    ∃ z : ℕ → AClock.Z, z 0 = start ∧ z (price+dt) = dest ∧ z price = target ∧
      (∀ s, 1 ≤ s → s ≤ n-j → z (time s) = middle s) ∧
      ∀ i < price+dt, AClock.tick T (z i) = some (z (i+1)) ∧ b-1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧
        ((z i).1 = 10 ↔ i = price) ∧ (i ≠ 0 → (z i).1 ≠ 3) ∧ ((z i).1 = 13 → (z i).2.2 (z i).2.1 = true) := by
  obtain ⟨u,u0,up,um,ua⟩ := hp
  obtain ⟨v,v0,vd,va⟩ := hq
  let z := fun i => if i < price then u i else v (i-price)
  have l (i : ℕ) (hi : i ≤ price) : z i = u i := by
    unfold z; split
    · rfl
    · rw [show i=price by omega,Nat.sub_self,v0,up]
  have r (i : ℕ) (hi : price ≤ i) : z i = v (i-price) := if_neg (by omega)
  refine ⟨z,(l _ (by omega)).trans u0,?_,(l _ le_rfl).trans up,?_,?_⟩
  · rw [r _ (by omega),Nat.add_sub_cancel_left,vd]
  · exact fun s h k => (l _ (ht s h k)).trans (um s h k)
  intro i hi
  by_cases p : i < price
  · rw [l _ p.le,l _ (by omega)]
    obtain ⟨a,c,d,e,f,g⟩ := ua i p
    exact ⟨a,c,d,iff_of_false e (by omega),fun h => f (by omega),fun h => (g h).elim⟩
  · rw [r _ (by omega),r _ (by omega),show i+1-price=i-price+1 by omega]
    obtain ⟨a,c,d,e,f,g⟩ := va (i-price) (by omega)
    exact ⟨a,c,d,e.trans (by omega),fun _ => f,g⟩

set_option maxHeartbeats 10000000 in


theorem Conjectures.Goldbach.TmRollingHoleAddition : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (b r : Bool) (s : Fin 18) => some (b,r,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
    ∀ (w r u : Bool),
    T 3 true = a u false 11 → T 8 true = a u false 11 →
    T 8 false = a false false 0 → T 11 r = a (!u) false 11 →
    T 11 (!r) = a (!w) false 5 → T 5 true = a w false 5 →
    T 5 false = a true true 12 → T 12 w = a false true 6 →
    T 12 (!w) = a (!w) false 1 → T 1 true = a w false 1 →
    T 1 false = a false true 12 → T 6 w = a true true 6 →
    T 6 (!w) = a (!r) true 7 → T 7 (!u) = a r true 7 →
    T 7 u = a r true 8 → T 0 r = a true false 0 →
    T 0 (!r) = a true false 10 → T 10 false = a false true 9 →
    T 10 true = a true false 13 → T 13 true = a true true 9 →
    T 9 true = a true true 2 → T 2 true = a (!r) true 3 →
    ∀ (b : ℤ) (f : ℤ → Bool) (n j h : ℕ),
    2 ≤ j → j < n → h+1 < j → f (b-1) = false → f (b+n+1) = false →
    let block := fun (g : ℤ → Bool) i => if b ≤ i ∧ i ≤ b+n then g i else f i
    let mark := fun l y : ℕ => block (fun i => if i = b+l then !r else decide (i ≠ b+y))
    let entry := fun l y : ℕ => ((3,b+l+1,mark l y) : Z)
    let v := fun s : ℕ => (h+s) % j
    let lap := fun s : ℕ =>
      2*s+2*(j-v s)+3+(if v s+1=j then 2*j+2 else 0)
    let time := fun s : ℕ => ∑ i ∈ Finset.range s, lap i
    let mid := fun s : ℕ => block (fun i =>
      if i < b+j then decide (i ≠ b+v s) else
      if i = b+j then !r else if i ≤ b+j+s then r else true)
    let x := (h+n) % j
    let endTape := block (fun i => decide (i ≠ b+x))
    let stop := ((13,b+j-2,block (fun i => decide (i ≠ b+j-2))) : Z)
    let price := time (n-j)+(n-j)+2
    let done := price + (if x+1=j then 3 else if x+2=j then 1 else 4)
    let dest := if x+1=j then entry (j+1) x else if x+2=j then stop else entry j x
    ∃ z : ℕ → Z, z 0 = entry j h ∧ z done = dest ∧
      z price = (10,b+j-1,endTape) ∧
      (∀ s, 1 ≤ s → s ≤ n-j → z (time s) = (8,b+j+s+1,mid s)) ∧
      (∀ i < done, tick (z i) = some (z (i+1)) ∧
        b-1 ≤ (z i).2.1 ∧ (z i).2.1 ≤ b+n+1 ∧
        ((z i).1 = 10 ↔ i = price) ∧ (i ≠ 0 → (z i).1 ≠ 3) ∧
        ((z i).1 = 13 → (z i).2.2 (z i).2.1 = true))) := by
  intro T Z a tick w r u a3 a8 b8 a11 b11 a5 b5 a12 b12 a1 b1 a6 b6 a7 b7 a0 b0 a10 b10 a13 a9 a2 b f n j hole hj hn hu hf he block mark entry v lap time middle x finalTape stop price done dest
  have loopseg (s : ℕ) (state : Fin 18) (h10 : state ≠ 10) (h13 : state ≠ 13) (rule : T state true = a u false 11) (hsn : s < n-j) (hv : v s < j)
      (hstep : v (s+1) = if v s+1=j then 0 else v s+1) :
      AClock.seg T (b-1) (b+n+1) (state,b+j+s+1,middle s) (8,b+j+((s+1:ℕ):ℤ)+1,middle (s+1)) (lap s) := by
    by_cases hw : v s+1=j
    · rw [if_pos hw] at hstep
      have e0 : (middle s) (b+j+s+1) = true := by
        simp only [middle, block, finalTape, ite_true]
        repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
      have z0 := step (T:=T) (f:=middle s) (l:=b-1) (h:=b+n+1) (p:=b+j+s+1) (s:=state) (b:=u) (r:=false) (t:=11) (by rw [e0]; exact rule) (by omega) (by omega) h10 h13
      rw [show (b+j+s+1) + (if false = true then (1:ℤ) else -1) = b+j+s by simp <;> omega] at z0
      clear e0
      let g1 := put (middle s) (b+j+s+1) (u)
      have z1 := back (T:=T) (f:=g1) (l:=b-1) (h:=b+n+1) (x:=b+j) (y:=b+j+s) a11 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i hi hj'
        unfold g1 put; rw [ite_eq_right (by omega)]
        simp only [middle, block, finalTape, ite_true]
        repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption)
      let g2 := fill (g1) (b+j+1) (b+j+s) (!u)
      have e2 : (g2) (b+j) = (!r) := by
        unfold g2 fill; rw [ite_eq_right (by omega)]
        unfold g1 put; rw [ite_eq_right (by omega)]
        simp only [middle, block, finalTape, ite_true]
        repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
      have z2 := step (T:=T) (f:=g2) (l:=b-1) (h:=b+n+1) (p:=b+j) (s:=11) (b:=!w) (r:=false) (t:=5) (by rw [e2]; exact b11) (by omega) (by omega) (by decide) (by decide)
      rw [show (b+j) + (if false = true then (1:ℤ) else -1) = b+j-1 by simp <;> omega] at z2
      clear e2
      let g3 := put (g2) (b+j) (!w)
      have z3 := back (T:=T) (f:=g3) (l:=b-1) (h:=b+n+1) (x:=b+v s) (y:=b+j-1) a5 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i hi hj'
        unfold g3 put; rw [ite_eq_right (by omega)]
        unfold g2 fill; rw [ite_eq_right (by omega)]
        unfold g1 put; rw [ite_eq_right (by omega)]
        simp only [middle, block, finalTape, ite_true]
        repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption)
      let g4 := fill (g3) (b+v s+1) (b+j-1) (w)
      have e4 : (g4) (b+v s) = false := by
        unfold g4 fill; rw [ite_eq_right (by omega)]
        unfold g3 put; rw [ite_eq_right (by omega)]
        unfold g2 fill; rw [ite_eq_right (by omega)]
        unfold g1 put; rw [ite_eq_right (by omega)]
        simp only [middle, block, finalTape, ite_true]
        repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
      have z4 := step (T:=T) (f:=g4) (l:=b-1) (h:=b+n+1) (p:=b+v s) (s:=5) (b:=true) (r:=true) (t:=12) (by rw [e4]; exact b5) (by omega) (by omega) (by decide) (by decide)
      rw [show (b+v s) + (if true = true then (1:ℤ) else -1) = b+v s+1 by simp <;> omega] at z4
      clear e4
      let g5 := put (g4) (b+v s) (true)
      have e5 : (g5) (b+v s+1) = (!w) := by
        unfold g5 put; rw [ite_eq_right (by omega)]
        unfold g4 fill; rw [ite_eq_right (by omega)]
        unfold g3 put; rw [ite_eq_left (by omega)]
      have z5 := step (T:=T) (f:=g5) (l:=b-1) (h:=b+n+1) (p:=b+v s+1) (s:=12) (b:=!w) (r:=false) (t:=1) (by rw [e5]; exact b12) (by omega) (by omega) (by decide) (by decide)
      rw [show (b+v s+1) + (if false = true then (1:ℤ) else -1) = b+j-1 by simp <;> omega] at z5
      clear e5
      let g6 := put (g5) (b+v s+1) (!w)
      have z6 := back (T:=T) (f:=g6) (l:=b-1) (h:=b+n+1) (x:=b-1) (y:=b+j-1) a1 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i hi hj'
        unfold g6 put; rw [ite_eq_right (by omega)]
        unfold g5 put; split
        · rfl
        unfold g4 fill; rw [ite_eq_right (by omega)]
        unfold g3 put; rw [ite_eq_right (by omega)]
        unfold g2 fill; rw [ite_eq_right (by omega)]
        unfold g1 put; rw [ite_eq_right (by omega)]
        simp only [middle,block]
        rw [ite_eq_left (by omega),ite_eq_left (by omega),decide_eq_true_eq]
        omega)
      let g7 := fill (g6) (b-1+1) (b+j-1) (w)
      have e7 : (g7) (b-1) = false := by
        unfold g7 fill; rw [ite_eq_right (by omega)]
        unfold g6 put; rw [ite_eq_right (by omega)]
        unfold g5 put; rw [ite_eq_right (by omega)]
        unfold g4 fill; rw [ite_eq_right (by omega)]
        unfold g3 put; rw [ite_eq_right (by omega)]
        unfold g2 fill; rw [ite_eq_right (by omega)]
        unfold g1 put; rw [ite_eq_right (by omega)]
        simp only [middle, block, finalTape, ite_true]
        repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
      have z7 := step (T:=T) (f:=g7) (l:=b-1) (h:=b+n+1) (p:=b-1) (s:=1) (b:=false) (r:=true) (t:=12) (by rw [e7]; exact b1) (by omega) (by omega) (by decide) (by decide)
      rw [show (b-1) + (if true = true then (1:ℤ) else -1) = b by simp <;> omega] at z7
      clear e7
      let g8 := put (g7) (b-1) (false)
      have e8 : (g8) (b) = w := by
        unfold g8 put; rw [ite_eq_right (by omega)]
        unfold g7 fill; rw [ite_eq_left (by omega)]
      have z8 := step (T:=T) (f:=g8) (l:=b-1) (h:=b+n+1) (p:=b) (s:=12) (b:=false) (r:=true) (t:=6) (by rw [e8]; exact a12) (by omega) (by omega) (by decide) (by decide)
      rw [show (b) + (if true = true then (1:ℤ) else -1) = b+1 by simp <;> omega] at z8
      clear e8
      let g9 := put (g8) (b) (false)
      have z9 := forward (T:=T) (f:=g9) (l:=b-1) (h:=b+n+1) (x:=b+1) (y:=b+j) a6 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i hi hj'
        unfold g9 put; rw [ite_eq_right (by omega)]
        unfold g8 put; rw [ite_eq_right (by omega)]
        unfold g7 fill; rw [ite_eq_left (by omega)])
      let g10 := fill (g9) (b+1) (b+j-1) (true)
      have e10 : (g10) (b+j) = (!w) := by
        unfold g10 fill; rw [ite_eq_right (by omega)]
        unfold g9 put; rw [ite_eq_right (by omega)]
        unfold g8 put; rw [ite_eq_right (by omega)]
        unfold g7 fill; rw [ite_eq_right (by omega)]
        unfold g6 put; rw [ite_eq_left (by omega)]
      have z10 := step (T:=T) (f:=g10) (l:=b-1) (h:=b+n+1) (p:=b+j) (s:=6) (b:=!r) (r:=true) (t:=7) (by rw [e10]; exact b6) (by omega) (by omega) (by decide) (by decide)
      rw [show (b+j) + (if true = true then (1:ℤ) else -1) = b+j+1 by simp <;> omega] at z10
      clear e10
      let g11 := put (g10) (b+j) (!r)
      have z11 := forward (T:=T) (f:=g11) (l:=b-1) (h:=b+n+1) (x:=b+j+1) (y:=b+j+s+1) a7 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i hi hj'
        unfold g11 put; rw [ite_eq_right (by omega)]
        unfold g10 fill; rw [ite_eq_right (by omega)]
        unfold g9 put; rw [ite_eq_right (by omega)]
        unfold g8 put; rw [ite_eq_right (by omega)]
        unfold g7 fill; rw [ite_eq_right (by omega)]
        unfold g6 put; rw [ite_eq_right (by omega)]
        unfold g5 put; rw [ite_eq_right (by omega)]
        unfold g4 fill; rw [ite_eq_right (by omega)]
        unfold g3 put; rw [ite_eq_right (by omega)]
        unfold g2 fill; rw [ite_eq_left (by omega)])
      let g12 := fill (g11) (b+j+1) (b+j+s+1-1) (r)
      have e12 : (g12) (b+j+s+1) = u := by
        unfold g12 fill; rw [ite_eq_right (by omega)]
        unfold g11 put; rw [ite_eq_right (by omega)]
        unfold g10 fill; rw [ite_eq_right (by omega)]
        unfold g9 put; rw [ite_eq_right (by omega)]
        unfold g8 put; rw [ite_eq_right (by omega)]
        unfold g7 fill; rw [ite_eq_right (by omega)]
        unfold g6 put; rw [ite_eq_right (by omega)]
        unfold g5 put; rw [ite_eq_right (by omega)]
        unfold g4 fill; rw [ite_eq_right (by omega)]
        unfold g3 put; rw [ite_eq_right (by omega)]
        unfold g2 fill; rw [ite_eq_right (by omega)]
        unfold g1 put; rw [ite_eq_left (by omega)]
      have z12 := step (T:=T) (f:=g12) (l:=b-1) (h:=b+n+1) (p:=b+j+s+1) (s:=7) (b:=r) (r:=true) (t:=8) (by rw [e12]; exact b7) (by omega) (by omega) (by decide) (by decide)
      rw [show (b+j+s+1) + (if true = true then (1:ℤ) else -1) = b+j+s+1+1 by simp <;> omega] at z12
      clear e12
      let g13 := put (g12) (b+j+s+1) (r)
      have chain := (append (append (append (append (append (append (append (append (append (append (append (append z0 z1 (by dsimp only; decide)) z2 (by dsimp only; decide)) z3 (by dsimp only; decide)) z4 (by dsimp only; decide)) z5 (by dsimp only; decide)) z6 (by dsimp only; decide)) z7 (by dsimp only; decide)) z8 (by dsimp only; decide)) z9 (by dsimp only; decide)) z10 (by dsimp only; decide)) z11 (by dsimp only; decide)) z12 (by dsimp only; decide))
      have tape : g13 = middle (s+1) := by
        funext i
        unfold g13 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g12 fill
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g11 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g10 fill
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g9 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g8 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g7 fill
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g6 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g5 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g4 fill
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g3 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g2 fill
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g1 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        dsimp only [middle,block,finalTape]
        simp only [hstep]
        split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he])

      rw [← tape]
      simp only [lap, if_pos hw]
      convert chain using 1 <;> first | rfl | omega | (simp only [Prod.mk.injEq]; constructor <;> first | rfl | constructor <;> first | rfl | omega)
    · rw [if_neg hw] at hstep
      have e0 : (middle s) (b+j+s+1) = true := by
        simp only [middle, block, finalTape, ite_true]
        repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
      have z0 := step (T:=T) (f:=middle s) (l:=b-1) (h:=b+n+1) (p:=b+j+s+1) (s:=state) (b:=u) (r:=false) (t:=11) (by rw [e0]; exact rule) (by omega) (by omega) h10 h13
      rw [show (b+j+s+1) + (if false = true then (1:ℤ) else -1) = b+j+s by simp <;> omega] at z0
      clear e0
      let g1 := put (middle s) (b+j+s+1) (u)
      have z1 := back (T:=T) (f:=g1) (l:=b-1) (h:=b+n+1) (x:=b+j) (y:=b+j+s) a11 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i hi hj'
        unfold g1 put; rw [ite_eq_right (by omega)]
        simp only [middle, block, finalTape, ite_true]
        repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption)
      let g2 := fill (g1) (b+j+1) (b+j+s) (!u)
      have e2 : (g2) (b+j) = (!r) := by
        unfold g2 fill; rw [ite_eq_right (by omega)]
        unfold g1 put; rw [ite_eq_right (by omega)]
        simp only [middle, block, finalTape, ite_true]
        repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
      have z2 := step (T:=T) (f:=g2) (l:=b-1) (h:=b+n+1) (p:=b+j) (s:=11) (b:=!w) (r:=false) (t:=5) (by rw [e2]; exact b11) (by omega) (by omega) (by decide) (by decide)
      rw [show (b+j) + (if false = true then (1:ℤ) else -1) = b+j-1 by simp <;> omega] at z2
      clear e2
      let g3 := put (g2) (b+j) (!w)
      have z3 := back (T:=T) (f:=g3) (l:=b-1) (h:=b+n+1) (x:=b+v s) (y:=b+j-1) a5 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i hi hj'
        unfold g3 put; rw [ite_eq_right (by omega)]
        unfold g2 fill; rw [ite_eq_right (by omega)]
        unfold g1 put; rw [ite_eq_right (by omega)]
        simp only [middle, block, finalTape, ite_true]
        repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption)
      let g4 := fill (g3) (b+v s+1) (b+j-1) (w)
      have e4 : (g4) (b+v s) = false := by
        unfold g4 fill; rw [ite_eq_right (by omega)]
        unfold g3 put; rw [ite_eq_right (by omega)]
        unfold g2 fill; rw [ite_eq_right (by omega)]
        unfold g1 put; rw [ite_eq_right (by omega)]
        simp only [middle, block, finalTape, ite_true]
        repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
      have z4 := step (T:=T) (f:=g4) (l:=b-1) (h:=b+n+1) (p:=b+v s) (s:=5) (b:=true) (r:=true) (t:=12) (by rw [e4]; exact b5) (by omega) (by omega) (by decide) (by decide)
      rw [show (b+v s) + (if true = true then (1:ℤ) else -1) = b+v s+1 by simp <;> omega] at z4
      clear e4
      let g5 := put (g4) (b+v s) (true)
      have e5 : (g5) (b+v s+1) = w := by
        unfold g5 put; rw [ite_eq_right (by omega)]
        unfold g4 fill; rw [ite_eq_left (by omega)]
      have z5 := step (T:=T) (f:=g5) (l:=b-1) (h:=b+n+1) (p:=b+v s+1) (s:=12) (b:=false) (r:=true) (t:=6) (by rw [e5]; exact a12) (by omega) (by omega) (by decide) (by decide)
      rw [show (b+v s+1) + (if true = true then (1:ℤ) else -1) = b+v s+2 by simp <;> omega] at z5
      clear e5
      let g6 := put (g5) (b+v s+1) (false)
      have z6 := forward (T:=T) (f:=g6) (l:=b-1) (h:=b+n+1) (x:=b+v s+2) (y:=b+j) a6 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i hi hj'
        unfold g6 put; rw [ite_eq_right (by omega)]
        unfold g5 put; rw [ite_eq_right (by omega)]
        unfold g4 fill; rw [ite_eq_left (by omega)])
      let g7 := fill (g6) (b+v s+2) (b+j-1) (true)
      have e7 : (g7) (b+j) = (!w) := by
        unfold g7 fill; rw [ite_eq_right (by omega)]
        unfold g6 put; rw [ite_eq_right (by omega)]
        unfold g5 put; rw [ite_eq_right (by omega)]
        unfold g4 fill; rw [ite_eq_right (by omega)]
        unfold g3 put; rw [ite_eq_left (by omega)]
      have z7 := step (T:=T) (f:=g7) (l:=b-1) (h:=b+n+1) (p:=b+j) (s:=6) (b:=!r) (r:=true) (t:=7) (by rw [e7]; exact b6) (by omega) (by omega) (by decide) (by decide)
      rw [show (b+j) + (if true = true then (1:ℤ) else -1) = b+j+1 by simp <;> omega] at z7
      clear e7
      let g8 := put (g7) (b+j) (!r)
      have z8 := forward (T:=T) (f:=g8) (l:=b-1) (h:=b+n+1) (x:=b+j+1) (y:=b+j+s+1) a7 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i hi hj'
        unfold g8 put; rw [ite_eq_right (by omega)]
        unfold g7 fill; rw [ite_eq_right (by omega)]
        unfold g6 put; rw [ite_eq_right (by omega)]
        unfold g5 put; rw [ite_eq_right (by omega)]
        unfold g4 fill; rw [ite_eq_right (by omega)]
        unfold g3 put; rw [ite_eq_right (by omega)]
        unfold g2 fill; rw [ite_eq_left (by omega)])
      let g9 := fill (g8) (b+j+1) (b+j+s+1-1) (r)
      have e9 : (g9) (b+j+s+1) = u := by
        unfold g9 fill; rw [ite_eq_right (by omega)]
        unfold g8 put; rw [ite_eq_right (by omega)]
        unfold g7 fill; rw [ite_eq_right (by omega)]
        unfold g6 put; rw [ite_eq_right (by omega)]
        unfold g5 put; rw [ite_eq_right (by omega)]
        unfold g4 fill; rw [ite_eq_right (by omega)]
        unfold g3 put; rw [ite_eq_right (by omega)]
        unfold g2 fill; rw [ite_eq_right (by omega)]
        unfold g1 put; rw [ite_eq_left (by omega)]
      have z9 := step (T:=T) (f:=g9) (l:=b-1) (h:=b+n+1) (p:=b+j+s+1) (s:=7) (b:=r) (r:=true) (t:=8) (by rw [e9]; exact b7) (by omega) (by omega) (by decide) (by decide)
      rw [show (b+j+s+1) + (if true = true then (1:ℤ) else -1) = b+j+s+1+1 by simp <;> omega] at z9
      clear e9
      let g10 := put (g9) (b+j+s+1) (r)
      have chain := (append (append (append (append (append (append (append (append (append z0 z1 (by dsimp only; decide)) z2 (by dsimp only; decide)) z3 (by dsimp only; decide)) z4 (by dsimp only; decide)) z5 (by dsimp only; decide)) z6 (by dsimp only; decide)) z7 (by dsimp only; decide)) z8 (by dsimp only; decide)) z9 (by dsimp only; decide))
      have tape : g10 = middle (s+1) := by
        funext i
        unfold g10 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g9 fill
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g8 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g7 fill
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g6 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g5 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g4 fill
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g3 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g2 fill
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        unfold g1 put
        split
        · first | omega | (dsimp only [middle,block,finalTape]; simp only [hstep]; split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]))
        dsimp only [middle,block,finalTape]
        simp only [hstep]
        split_ifs <;> first | rfl | omega | (simp <;> omega) | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he])

      rw [← tape]
      simp only [lap, if_neg hw]
      convert chain using 1 <;> first | rfl | omega | (simp only [Prod.mk.injEq]; constructor <;> first | rfl | constructor <;> first | rfl | omega)
  have finish (hv : v (n-j) < j) (hlast : v (n-j) = x) :
      AClock.seg T (b-1) (b+n+1) (8,b+j+((n-j:ℕ):ℤ)+1,middle (n-j)) (10,b+j-1,finalTape) ((n-j)+2) := by
    have e0 : (middle (n-j)) (b+n+1) = false := by
      simp only [middle, block, finalTape, ite_true]
      repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
    have z0 := step (T:=T) (f:=middle (n-j)) (l:=b-1) (h:=b+n+1) (p:=b+n+1) (s:=8) (b:=false) (r:=false) (t:=0) (by rw [e0]; exact b8) (by omega) (by omega) (by decide) (by decide)
    rw [show (b+n+1) + (if false = true then (1:ℤ) else -1) = b+n by simp <;> omega] at z0
    clear e0
    let g1 := put (middle (n-j)) (b+n+1) (false)
    have z1 := back (T:=T) (f:=g1) (l:=b-1) (h:=b+n+1) (x:=b+j) (y:=b+n) a0 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
      intro i hi hj'
      unfold g1 put; rw [ite_eq_right (by omega)]
      simp only [middle, block, finalTape, ite_true]
      repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption)
    let g2 := fill (g1) (b+j+1) (b+n) (true)
    have e2 : (g2) (b+j) = (!r) := by
      unfold g2 fill; rw [ite_eq_right (by omega)]
      unfold g1 put; rw [ite_eq_right (by omega)]
      simp only [middle, block, finalTape, ite_true]
      repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
    have z2 := step (T:=T) (f:=g2) (l:=b-1) (h:=b+n+1) (p:=b+j) (s:=0) (b:=true) (r:=false) (t:=10) (by rw [e2]; exact b0) (by omega) (by omega) (by decide) (by decide)
    rw [show (b+j) + (if false = true then (1:ℤ) else -1) = b+j-1 by simp <;> omega] at z2
    clear e2
    let g3 := put (g2) (b+j) (true)
    have chain := (append (append z0 z1 (by dsimp only; decide)) z2 (by dsimp only; decide))
    have tape : g3 = finalTape := by
      funext i
      dsimp only [g3, g2, g1,put,fill,middle,block,finalTape]
      rw [hlast]
      try simp only [ite_true]
      repeat' first | (with_reducible rfl) | omega | (apply branch; all_goals intro) | split | (rw [decide_eq_true_eq]; omega) | (rw [decide_eq_false_iff_not]; omega) | (symm; rw [decide_eq_true_eq]; omega) | (symm; rw [decide_eq_false_iff_not]; omega) | omega | (rw [show i = b-1 by omega, hf]) | (rw [show i = b+↑n+1 by omega, he]) | assumption
    rw [← tape]

    rw [show b+↑j+↑(n-j:ℕ)+1 = b+↑n+1 by omega]
    convert chain using 1 <;> first | rfl | omega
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
  have vl : v (n-j) = x := by
    unfold v x
    conv_rhs => rw [show hole+n=hole+(n-j)+j by omega, Nat.add_mod_right]
  have inc (s : ℕ) : time (s+1) = time s + lap s := by
    unfold time
    rw [Finset.sum_range_succ]
  have hmark : middle 0 = mark j hole := by
    funext i
    have h0 : v 0 = hole := by simp [v,Nat.mod_eq_of_lt (show hole < j by omega)]
    simp only [middle,block,mark,h0,Nat.cast_zero,add_zero]
    split_ifs <;> first | rfl | omega | (symm;rw [decide_eq_true_eq];omega)
  have prefixSeg (s : ℕ) (hs : 1 ≤ s) (hsn : s ≤ n-j) :
      AClock.seg T (b-1) (b+n+1) (entry j hole) (8,b+j+s+1,middle s) (time s) := by
    induction s, hs using Nat.le_induction with
    | base =>  
      have t1 : time 1 = lap 0 := by simp [time]
      rw [t1]
      simpa only [Nat.cast_zero,add_zero,Nat.zero_add,Nat.cast_one,hmark,entry] using loopseg 0 3 (by decide) (by decide) a3 (by omega) (hv 0) (vs 0)
    | succ s hs ih =>
      rw [inc s]
      exact AClock.append (ih (by omega)) (loopseg s 8 (by decide) (by decide) a8 (by omega) (hv s) (vs s)) (by change (8 : Fin 18) ≠ 3;decide)
  have allSeg := AClock.append (prefixSeg (n-j) (by omega) le_rfl) (finish (hv _) vl) (by change (8 : Fin 18) ≠ 3;decide)
  rw [← Nat.add_assoc] at allSeg
  obtain ⟨z,hz,hd,ht⟩ := allSeg
  refine glue T b n j price (if x+1=j then 3 else if x+2=j then 1 else 4) (entry j hole) (10,b+j-1,finalTape) dest time (fun s => (8,b+j+s+1,middle s)) ?_ ?_ ?_
  · intro s hs hsn
    unfold price
    have h : time s ≤ time (n-j) := Finset.sum_le_sum_of_subset (Finset.range_mono hsn)
    omega
  · refine ⟨z,hz,hd,?_,ht⟩
    intro s hs hsn
    obtain ⟨y,hy,hy',hu'⟩ := prefixSeg s hs hsn
    have bound : time s ≤ time (n-j) := by
      have aux (d : ℕ) (h : s ≤ d) : time s ≤ time d := by
        induction d,h using Nat.le_induction with
        | base => exact le_rfl
        | succ d hd ih =>
          rw [inc d]
          omega
      exact aux _ hsn
    have same (i : ℕ) (hi : i ≤ time s) : z i = y i := by
      induction i with
      | zero => exact hz.trans hy.symm
      | succ i ih =>
        have j1 := (ht i (by omega)).1
        rw [ih (by omega)] at j1
        exact Option.some.inj (j1.symm.trans (hu' i (by omega)).1)
    exact (same _ le_rfl).trans hy'
  · exact rollTail T r a10 b10 a13 a9 a2 b f n j x hj hn (Nat.mod_lt _ (by omega))
