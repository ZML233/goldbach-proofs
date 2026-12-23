import Mathlib
namespace AClock
abbrev Z := Fin 18 × ℤ × (ℤ → Bool)
abbrev Mach := Fin 18 → Bool → Option (Bool × Bool × Fin 18)
def tick (T : Mach) (z : Z) : Option Z :=
  (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
def ok (s : Fin 18) := s ∈ ({1,5,6,7,8,11,12,16,17} : Finset (Fin 18))
def inner (s : Fin 18) := s ≠ 8 ∧ s ≠ 16
instance (s : Fin 18) : Decidable (ok s) := by unfold ok; infer_instance
instance (s : Fin 18) : Decidable (inner s) := by unfold inner; infer_instance
def seg (T : Mach) (lo hi : ℤ) (x y : Z) (k : ℕ) : Prop :=
  ∃ w : ℕ → Z, w 0 = x ∧ w k = y ∧ ∀ i : ℕ, i < k →
    tick T (w i) = some (w (i+1)) ∧ lo ≤ (w i).2.1 ∧ (w i).2.1 ≤ hi ∧ ok (w i).1 ∧
    (0 < i → inner (w i).1) ∧ (w i).1 ≠ 15
def put (f : ℤ → Bool) (x : ℤ) (b : Bool) := fun i => if i = x then b else f i
def mid (f : ℤ → Bool) (x r y : ℤ) := put (put f x false) y (decide (x ≠ r))
def after (b : Bool) (f : ℤ → Bool) (x r y : ℤ) := put (put (mid f x r y) (y+1) false) x b
variable {T : Mach} {l h : ℤ}
theorem append {a b c : Z} {m n : ℕ} (p : seg T l h a b m) (q : seg T l h b c n) (hb : inner b.1) :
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
    (ht : T s (f p) = some (b,r,t)) (hl : l ≤ p) (hh : p ≤ h) (hs : ok s) (hs' : s ≠ 15) :
    seg T l h (s,p,f) (t,p+(if r then 1 else -1),put f p b) 1 := by
  refine ⟨fun i => if i=0 then (s,p,f) else (t,p+(if r then 1 else -1),put f p b),rfl,rfl,?_⟩
  intro j hj
  have : j=0 := by omega
  subst j
  exact ⟨by simp [tick,ht];rfl,hl,hh,hs,fun e => (Nat.lt_irrefl _ e).elim,hs'⟩
def fill (f : ℤ → Bool) (x y : ℤ) (b : Bool) := fun i => if x ≤ i ∧ i ≤ y then b else f i
theorem forward {s : Fin 18} {x y : ℤ} {f : ℤ → Bool} {r w : Bool}
    (ht : T s r = some (w,true,s)) (hs : ok s) (hz : inner s) (hz' : s ≠ 15)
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
    (ht : T s r = some (w,false,s)) (hs : ok s) (hz : inner s) (hz' : s ≠ 15)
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
theorem tagGlue (T : AClock.Mach) (l h : ℤ) (time len : ℕ → ℕ) (q : ℕ → AClock.Z)
    (t0 : time 0 = 0) (stepT : ∀ i, time (i+1) = time i + len i)
    (pos : ∀ i, 0 < len i)
    (tagged : ∀ i, (q i).1 = 8 ∨ (q i).1 = 16)
    (m : ℕ) (lap : ∀ s < m, seg T l (h-1) (q s) (q (s+1)) (len s)) :
    ∃ v : ℕ → AClock.Z, (∀ s ≤ m, v (time s) = q s) ∧
      (∀ i < time m, AClock.tick T (v i) = some (v (i+1)) ∧
        l ≤ (v i).2.1 ∧ (v i).2.1 < h ∧ ok (v i).1) ∧
      ∀ i ≤ time m, (((v i).1 = 8 ∨ (v i).1 = 16) ↔
        ∃ s ≤ m, i = time s) := by
  have mo : StrictMono time := strictMono_nat_of_lt_succ fun i => by rw [stepT]; exact Nat.lt_add_of_pos_right (pos i)
  induction m with
  | zero =>
    refine ⟨fun _ => q 0,fun s hs => by rw [Nat.eq_zero_of_le_zero hs],?_,?_⟩
    · intro i hi; omega
    · intro i hi;exact iff_of_true (tagged 0) ⟨0,le_rfl,by omega⟩
  | succ m ih =>
    obtain ⟨f,fq,ft,fe⟩ := ih (fun s hs => lap s (by omega))
    obtain ⟨g,g0,g1,gt⟩ := lap m (by omega)
    let v := fun i => if i < time m then f i else g (i-time m)
    have left (i : ℕ) (hi : i ≤ time m) : v i = f i := by
      unfold v
      split
      · rfl
      · rw [show i=time m by omega,Nat.sub_self,g0,fq m le_rfl]
    have right (i : ℕ) (hi : time m ≤ i) : v i = g (i-time m) := ite_eq_right (by omega)
    have endT := stepT m
    have mark (s : ℕ) (hs : s ≤ m+1) : v (time s) = q s := by
      by_cases hs' : s ≤ m
      · rw [left _ (mo.monotone hs'),fq _ hs']
      · rw [show s = m+1 by omega,right _ (by omega),endT,Nat.add_sub_cancel_left,g1]
    refine ⟨v,mark,?_,?_⟩
    · intro i hi
      by_cases h' : i < time m
      · rw [left _ h'.le,left _ h']
        exact ft i h'
      rw [right _ (by omega),right _ (by omega),show i+1-time m = i-time m+1 by omega]
      obtain ⟨a,b,c,d,_⟩ := gt (i-time m) (by omega)
      exact ⟨a,b,by omega,d⟩
    · intro i hi
      constructor
      · intro ht
        by_cases h' : i ≤ time m
        · rw [left _ h'] at ht
          obtain ⟨s,hs,e⟩ := (fe i h').mp ht
          exact ⟨s,by omega,e⟩
        by_cases e : i = time (m+1)
        · exact ⟨m+1,le_rfl,e⟩
        rw [right _ (by omega)] at ht
        have t := (gt (i-time m) (by omega)).2.2.2.2.1 (by omega)
        exact (ht.elim t.1 t.2).elim
      · rintro ⟨s,hs,rfl⟩
        rw [mark _ hs]
        exact tagged s

theorem Conjectures.Goldbach.TmTaggedResidueReturn : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (v r : Bool) (s : Fin 18) => some (v,r,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)
    ∀ r u w tag : Bool,
    T 8 true = a u false 11 → T 11 r = a (!u) false 11 →
    T 11 (!r) = a (!w) false 5 → T 5 false = a w false 5 →
    T 5 true = a w false 12 → T 12 false = a false true 1 →
    T 12 true = a true true 6 → T 6 w = a false true 6 →
    T 6 (!w) = a (!r) true 7 → T 1 w = a true true 1 →
    T 1 (!w) = a (!r) true (if tag then 17 else 7) →
    T 7 (!u) = a r true 7 → T 7 u = a r true 8 →
    (tag = true → T 17 (!u) = a r true 17 ∧ T 17 u = a r true 16 ∧
      T 16 true = a u false 11) →
    let steps := fun (j x z s : ℕ) => ∑ i ∈ Finset.range s,
      (2*(z+i)+2*((x+i) % j)+7)
    let panel := fun (b : ℤ) (f : ℤ → Bool) (j x z m s : ℕ) =>
      fun i : ℤ => if b ≤ i ∧ i < b+j+z+2+m then
        if i ≤ b+j then decide (b < i ∧ i ≤ b+↑(j-(x+s) % j)) else
        if i=b+j+1 then !r else if i < b+j+z+2+s then r else true
        else f i
    ∀ (b : ℤ) (f : ℤ → Bool) (j x z m : ℕ), 2 ≤ j → x < j →
    let state := fun s : ℕ => if tag = true ∧ 0 < s ∧ (x+s) % j = 0
      then (16 : Fin 18) else 8
    let k := (x+m)/j
    let cost := steps j x z m
    cost+j*k*(j*(k-1)+2*((x+m) % j)) = m*(2*z+2*x+2*m+5) ∧
    ∃ v : ℕ → Z,
      (∀ s ≤ m, v (steps j x z s) = (state s,b+j+z+2+s,panel b f j x z m s)) ∧
      (∀ i < cost, tick (v i) = some (v (i+1)) ∧
        b ≤ (v i).2.1 ∧ (v i).2.1 < b+j+z+2+m ∧
        (v i).1 ∈ ({1,5,6,7,8,11,12,16,17} : Finset (Fin 18))) ∧
      ∀ i ≤ cost, (((v i).1 = 8 ∨ (v i).1 = 16) ↔
        ∃ s ≤ m, i = steps j x z s)) := by
  intro T Z a tick r u w tag a8 a11 b11 a5 b5 a12 b12 a6 b6 a1 b1 a7 b7 ht steps panel b f j x z m hj hx state k cost
  have costEq : cost+j*k*(j*(k-1)+2*((x+m) % j)) = m*(2*z+2*x+2*m+5) := by
    have aux (n : ℕ) :
        steps j x z n + j*((x+n)/j)*(j*(((x+n)/j)-1)+2*((x+n) % j)) =
          n*(2*z+2*x+2*n+5) := by
      induction n with
      | zero => simp [steps,Nat.div_eq_of_lt hx]
      | succ n ih =>
        have hj' : 0 < j := by omega
        have hh := Nat.mod_add_div (x+n) j
        have hl := Nat.mod_lt (x+n) hj'
        have st : steps j x z (n+1) = steps j x z n + (2*(z+n)+2*((x+n) % j)+7) :=
          Finset.sum_range_succ _ _
        rw [st, ← Nat.add_assoc x n 1]
        generalize (x+n) / j = q at ih hh ⊢
        generalize (x+n) % j = d at ih hh hl ⊢
        by_cases h : d+1 < j
        · have e : x+n+1 = d+1+j*q := by omega
          rw [e, Nat.add_mul_div_left _ _ hj', Nat.div_eq_of_lt h, zero_add,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
          linarith
        · have e : x+n+1 = j*(q+1) := by rw [Nat.mul_add]; omega
          rw [e, Nat.mul_div_cancel_left _ hj', Nat.mul_mod_right, Nat.add_sub_cancel]
          have hd : d+1 = j := by omega
          cases q with
          | zero => simp only [Nat.mul_zero] at hh ih; linarith
          | succ q =>
            rw [Nat.add_sub_cancel] at ih
            have he := congrArg (fun t : ℕ => j*(q+1)*t) hd
            linarith
    exact aux m
  have lap (s : ℕ) (hs : s < m) :
      seg T b (b+j+z+2+m-1)
        (state s,b+j+z+2+s,panel b f j x z m s)
        (state (s+1),b+j+z+2+↑(s+1:ℕ),panel b f j x z m (s+1))
        (2*(z+s)+2*((x+s) % j)+7) := by
    let v := (x+s) % j
    have hv : v < j := Nat.mod_lt _ (by omega)
    have vn : (x+(s+1)) % j = if v+1=j then 0 else v+1 := by
      have eq : (x+(s+1)) % j = (v+1) % j := by unfold v;rw [Nat.mod_add_mod,Nat.add_assoc]
      rw [eq]
      split
      · rename_i ha;rw [ha,Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    let p := b+j+1
    let q := b+j+z+2+s
    let h := b+↑(j-v)
    let c : Fin 18 := if v+1=j then 1 else 6
    let d := decide (v+1=j)
    let e : Fin 18 := if tag=true ∧ v+1=j then 17 else 7
    let g0 := panel b f j x z m s
    let g1 := put g0 q u
    let g2 := fill g1 (p+1) (q-1) (!u)
    let g3 := put g2 p (!w)
    let g4 := fill g3 (h+1) (p-1) w
    let g5 := put g4 h w
    let g6 := g5
    let g7 := fill g6 h (p-1) d
    let g8 := put g7 p (!r)
    let g9 := fill g8 (p+1) (q-1) r
    let g10 := put g9 q r

    have pp : p = b+j+1 := rfl
    have qq : q = b+j+z+2+s := rfl
    have hh : h = b+↑(j-v) := rfl
    have vv : v = (x+s) % j := rfl
    have jm0 : ((j-v:ℕ):ℤ) = (j:ℤ)-v := Int.ofNat_sub hv.le
    have st : T (state s) true = a u false 11 ∧ ok (state s) ∧ state s ≠ 15 := by
      unfold state
      split
      · rename_i ha;exact ⟨(ht ha.1).2.2,by decide,by decide⟩
      · exact ⟨a8,by decide,by decide⟩
    have ec : ok c ∧ inner c ∧ c ≠ 15 ∧ T c w = a d true c ∧ T c (!w) = a (!r) true e := by
      unfold c d e
      by_cases ha : v+1=j
      · simp only [ha,ite_true,decide_true,and_true]
        exact ⟨by decide,by decide,by decide,a1,b1⟩
      · simp only [ha,ite_false,decide_false,and_false]
        exact ⟨by decide,by decide,by decide,a6,b6⟩
    have ee : ok e ∧ inner e ∧ e ≠ 15 ∧ T e (!u) = a r true e ∧ T e u = a r true (state (s+1)) := by
      unfold state e
      rw [vn]
      by_cases ha : v+1=j
      · simp only [ha,ite_true,and_true,Nat.succ_pos]
        split
        · rename_i ht';exact ⟨by decide,by decide,by decide,(ht ht').1,(ht ht').2.1⟩
        · exact ⟨by decide,by decide,by decide,a7,b7⟩
      · simp only [ha,ite_false,Nat.succ_ne_zero,and_false]
        exact ⟨by decide,by decide,by decide,a7,b7⟩

    have r1 : g0 (q) = true := by
      dsimp only [g0,put,fill,panel]
      rw [ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    have t1 := step (b:=u) (T:=T) (f:=g0) (l:=b) (h:=b+j+z+2+m-1) (s:=(state s)) (t:=11) (p:=q) (r:=false) (by rw [r1];exact st.1) (by omega) (by omega) st.2.1 st.2.2
    have t2 := back (T:=T) (f:=g1) (l:=b) (h:=b+j+z+2+m-1) (x:=p) (y:=q-1) a11
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i li ui
        dsimp only [g0,g1,put,fill,panel]
        rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)])
    have r3 : g2 (p) = (!r) := by
      dsimp only [g0,g1,g2,put,fill,panel]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    have t3 := step (b:=(!w)) (T:=T) (f:=g2) (l:=b) (h:=b+j+z+2+m-1) (s:=11) (t:=5) (p:=p) (r:=false) (by rw [r3];exact b11) (by omega) (by omega) (by decide) (by decide)
    have t4 := back (T:=T) (f:=g3) (l:=b) (h:=b+j+z+2+m-1) (x:=h) (y:=p-1) a5
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by
        intro i li ui
        dsimp only [g0,g1,g2,g3,put,fill,panel]
        rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),decide_eq_false_iff_not];omega)
    have r5 : g4 (h) = true := by
      dsimp only [g0,g1,g2,g3,g4,put,fill,panel]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega),decide_eq_true_eq];omega
    have t5 := step (b:=w) (T:=T) (f:=g4) (l:=b) (h:=b+j+z+2+m-1) (s:=5) (t:=12) (p:=h) (r:=false) (by rw [r5];exact b5) (by omega) (by omega) (by decide) (by decide)
    have rc : T 12 (g5 (h-1)) = a (g5 (h-1)) true c := by
      dsimp only [g0,g1,g2,g3,g4,g5,put,fill,panel]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
      unfold c
      split
      · rw [decide_eq_false (by omega)];exact a12
      · rw [decide_eq_true (by omega)];exact b12
    have t6 := step (T:=T) (f:=g5) (l:=b) (h:=b+j+z+2+m-1) (s:=12) (t:=c) (p:=h-1) (r:=true) rc (by omega) (by omega) (by decide) (by decide)
    have same : put g5 (h-1) (g5 (h-1)) = g5 := by funext i;unfold put;split <;> first | rfl | subst i;rfl
    rw [same,show h-1+(if true=true then (1:ℤ) else -1)=h by simp] at t6
    have t7 := forward (T:=T) (f:=g6) (l:=b) (h:=b+j+z+2+m-1) (x:=h) (y:=p) ec.2.2.2.1
      ec.1 ec.2.1 ec.2.2.1 (by omega) (by omega) (by omega) (by
        intro i li ui
        dsimp only [g0,g1,g2,g3,g4,g5,g6,put,fill,panel]
        by_cases hi : i=h
        · rw [ite_eq_left hi]
        · rw [ite_eq_right hi,ite_eq_left (by omega)])
    have r8 : g7 (p) = (!w) := by
      dsimp only [g0,g1,g2,g3,g4,g5,g6,g7,put,fill,panel]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    have t8 := step (b:=(!r)) (T:=T) (f:=g7) (l:=b) (h:=b+j+z+2+m-1) (s:=c) (t:=e) (p:=p) (r:=true) (by rw [r8];exact ec.2.2.2.2) (by omega) (by omega) ec.1 ec.2.2.1
    have t9 := forward (T:=T) (f:=g8) (l:=b) (h:=b+j+z+2+m-1) (x:=p+1) (y:=q) ee.2.2.2.1
      ee.1 ee.2.1 ee.2.2.1 (by omega) (by omega) (by omega) (by
        intro i li ui
        dsimp only [g0,g1,g2,g3,g4,g5,g6,g7,g8,put,fill,panel]
        rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)])
    have r10 : g9 (q) = u := by
      dsimp only [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,put,fill,panel]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    have t10 := step (b:=r) (T:=T) (f:=g9) (l:=b) (h:=b+j+z+2+m-1) (s:=e) (t:=(state (s+1))) (p:=q) (r:=true) (by rw [r10];exact ee.2.2.2.2) (by omega) (by omega) ee.1 ee.2.2.1
    have u2 := AClock.append t1 t2 (by dsimp only;decide)
    have u3 := AClock.append u2 t3 (by dsimp only;decide)
    have u4 := AClock.append u3 t4 (by dsimp only;decide)
    have u5 := AClock.append u4 t5 (by dsimp only;decide)
    have u6 := AClock.append u5 t6 (by dsimp only;decide)
    have u7 := AClock.append u6 t7 ec.2.1
    have u8 := AClock.append u7 t8 ec.2.1
    have u9 := AClock.append u8 t9 ee.2.1
    have u10 := AClock.append u9 t10 ee.2.1

    have teq : g10 = panel b f j x z m (s+1) := by
      funext i
      have ep : p = b+j+1 := rfl
      have eq : q = b+j+z+2+s := rfl
      have eh : h = b+↑(j-v) := rfl
      have old : (x+s) % j = v := rfl
      have jm : ((j-v:ℕ):ℤ) = (j:ℤ)-v := Int.ofNat_sub hv.le
      by_cases iq : i=q
      · rw [show g10 i = r from ite_eq_left iq]
        simp only [panel,ite_eq_left (show b ≤ i ∧ i < b+j+z+2+m by omega),
          ite_eq_right (show ¬ i ≤ b+j by omega),ite_eq_right (show ¬ i=b+j+1 by omega),
          ite_eq_left (show i < b+j+z+2+↑(s+1:ℕ) by omega)]
      rw [show g10 i = g9 i from ite_eq_right iq]
      by_cases ipq : p+1 ≤ i ∧ i ≤ q-1
      · rw [show g9 i = r from ite_eq_left ipq]
        simp only [panel,ite_eq_left (show b ≤ i ∧ i < b+j+z+2+m by omega),
          ite_eq_right (show ¬ i ≤ b+j by omega),ite_eq_right (show ¬ i=b+j+1 by omega),
          ite_eq_left (show i < b+j+z+2+↑(s+1:ℕ) by omega)]
      rw [show g9 i = g8 i from ite_eq_right ipq]
      by_cases ip : i=p
      · rw [show g8 i = !r from ite_eq_left ip]
        simp only [panel,ite_eq_left (show b ≤ i ∧ i < b+j+z+2+m by omega),
          ite_eq_right (show ¬ i ≤ b+j by omega),ite_eq_left (show i=b+j+1 by omega)]
      rw [show g8 i = g7 i from ite_eq_right ip]
      by_cases ih : h ≤ i ∧ i ≤ p-1
      · rw [show g7 i = d from ite_eq_left ih]
        simp only [panel,ite_eq_left (show b ≤ i ∧ i < b+j+z+2+m by omega),
          ite_eq_left (show i ≤ b+j by omega),vn,d]
        by_cases cc : v+1=j <;> simp [cc] <;> omega
      have orig : g7 i = g0 i := by
        simp only [g7,g6,g5,g4,g3,g2,g1,put,fill,ite_eq_right ih,ite_eq_right ipq,
          ite_eq_right ip,ite_eq_right iq,ite_eq_right (show ¬i=h by omega),
          ite_eq_right (show ¬ (h+1 ≤ i ∧ i ≤ p-1) by omega)]
      have jnext : ((j-(v+1):ℕ):ℤ) = (j:ℤ)-((v+1:ℕ):ℤ) := Int.ofNat_sub hv
      rw [orig]
      simp only [g0,panel,vn,old]
      by_cases ij : i ≤ b+j
      · have ii : i < b + ↑(j-v) := by omega
        have ni : i ≤ b + ↑(j-(if v+1=j then 0 else v+1)) := by
          split
          · simp only [Nat.sub_zero]; exact ij
          · rw [jnext];omega
        simp only [ite_eq_left ij,ii.le,ni,and_true]
      · have qi : q < i := by omega
        simp only [ite_eq_right ij,ite_eq_right (show ¬ i=b+j+1 by omega),
          ite_eq_right (show ¬i < b+j+z+2+s by omega),
          ite_eq_right (show ¬i < b+j+z+2+↑(s+1:ℕ) by omega)]

    rw [← teq,show b+j+z+2+↑(s+1:ℕ)=q+1 by omega]
    have d1 : (q-1-p).toNat = z+s := by omega
    have d2 : (p-1-h).toNat = v := by omega
    have d3 : (p-h).toNat = v+1 := by omega
    have d4 : (q-(p+1)).toNat = z+s := by omega
    rw [d1,d2,d3,d4] at u10
    convert u10 using 1 <;> first | rfl | omega
  refine ⟨costEq, ?_⟩
  exact tagGlue T b (b+j+z+2+m) (steps j x z)
    (fun s => 2*(z+s)+2*((x+s) % j)+7)
    (fun s => (state s,b+j+z+2+s,panel b f j x z m s))
    (by simp [steps]) (fun i => by simp only [steps,Finset.sum_range_succ])
    (fun i => by omega)
    (fun i => by dsimp only [state];split <;> simp) m lap
