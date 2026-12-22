import Mathlib
/- Step and travel adapt our TmTemporaryWriteProbeOptimum argument.
Use a single distance longer than the state count. A return on blank
interior cells alone is then impossible. Two outbound states and two
halt states force both returns to use only marked cells if k is small.
Now count on marked symbols at the last two return positions.
In the construction the start state doubles as a return state. -/
namespace WalkProbe
abbrev Z (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Mach (k : ℕ) := Fin k → Option (Move k) × Option (Move k)
variable {k : ℕ} {M : Mach k}
def read (M : Mach k) (c : Z k) := if c.2.2 c.2.1 then (M c.1).2 else (M c.1).1
def step (M : Mach k) (c : Z k) : Option (Z k) :=
  (read M c).map fun (w,d,q) => (q,c.2.1 + (if d then 1 else -1), fun i => if i = c.2.1 then w else c.2.2 i)
def Run (M : Mach k) (z : ℕ → Z k) (n : ℕ) :=
  ∀ t < n, step M (z t) = some (z (t+1))

lemma move {a b : Z k} (h : step M a = some b) :
    ∃ w d, read M a = some (w,d,b.1) ∧ b.2.1 = a.2.1 + (if d then 1 else -1) ∧
      b.2.2 = fun i => if i = a.2.1 then w else a.2.2 i := by
  obtain ⟨⟨w,d,q⟩,e,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨w,d,e,rfl,rfl⟩

lemma hit {T : Bool → ℕ} {z : Bool → ℕ → Z k} {r : ℤ}
    (ha : ∀ b, Run M (z b) (T b)) (hs : ∀ b, step M (z b (T b)) = none)
    (q : (z false 0).1 = (z true 0).1) (x : (z false 0).2.1 = (z true 0).2.1)
    (y : ∀ i, i ≠ r → (z false 0).2.2 i = (z true 0).2.2 i)
    (ne : (z false (T false)).1 ≠ (z true (T true)).1) :
    ∃ t ≤ T false, (z false t).2.1 = r := by
  by_contra! hn
  have syn (t : ℕ) (lt : t ≤ T false) (rt : t ≤ T true) :
      (z false t).1 = (z true t).1 ∧ (z false t).2.1 = (z true t).2.1 ∧
      (∀ i, i ≠ r → (z false t).2.2 i = (z true t).2.2 i) ∧
      read M (z false t) = read M (z true t) := by
    induction t with
    | zero =>
      refine ⟨q,x,y,?_⟩
      unfold read
      rw [y _ (hn 0 lt),x,q]
    | succ t ih =>
      obtain ⟨_,e,f,g⟩ := ih (by omega) (by omega)
      obtain ⟨w,d,a,b,c⟩ := move (ha false t lt)
      obtain ⟨w',d',a',b',c'⟩ := move (ha true t rt)
      rw [a,a'] at g
      obtain ⟨rfl,rfl,s⟩ := Prod.mk.inj (Option.some.inj g) |>.imp_right Prod.mk.inj
      have l := b.trans ((congrArg (· + (if d then 1 else -1 : ℤ)) e).trans b'.symm)
      have u (i) (p : i ≠ r) : (z false (t+1)).2.2 i = (z true (t+1)).2.2 i := by
        simp only [c,c',e,f _ p]
      refine ⟨s,l,u,?_⟩
      unfold read
      rw [u _ (hn _ lt),l,s]
  rcases lt_trichotomy (T false) (T true) with h|h|h
  · have p := (syn _ le_rfl h.le).2.2.2
    rw [(move (ha true _ h)).choose_spec.choose_spec.1] at p
    have := hs false
    simp [step,p] at this
  · exact ne ((syn _ le_rfl h.le).1.trans (congrArg (fun i => (z true i).1) h))
  · have p := (syn _ h.le le_rfl).2.2.2.symm
    rw [(move (ha false _ h)).choose_spec.choose_spec.1] at p
    have := hs true
    simp [step,p] at this

lemma slope {z : ℕ → Z k} {n} (h : Run M z n) {a b : ℕ} (l : a ≤ b) (r : b ≤ n) :
    (z a).2.1 - (b-a : ℤ) ≤ (z b).2.1 ∧ (z b).2.1 ≤ (z a).2.1 + (b-a : ℤ) := by
  induction b, l using Nat.le_induction with
  | base => simp
  | succ b l ih =>
    have := ih (by omega)
    obtain ⟨_,d,_,p,_⟩ := move (h b r)
    split at p <;> omega

def tag (r : ℕ) (b : Bool) (x : ℤ) := if x = r then b else decide (x+1=(r:ℤ))
def op (M : Mach k) (s : Fin k) (b : Bool) := if b then (M s).2 else (M s).1
lemma geo {r} (M : Mach k) (q : Fin k) (A : Bool → Fin k) (ai : Function.Injective A)
    (z : Bool → ℕ → Z k) (hz : ∀ b, (Run M (z b) (2*r) ∧ step M (z b (2*r)) = none)
       ∧ z b 0 = (q,0,tag r b) ∧ z b (2*r) = (A b,0,tag r b)) :
    ∀ b t, t ≤ 2*r → (z b t).2.1 = if t ≤ r then (t:ℤ) else 2*r-(t:ℤ) := by
  have ha (b) : Run M (z b) (2*r) := (hz b).1.1
  have hs (b) : step M (z b (2*r)) = none := (hz b).1.2
  have beg (b) := (hz b).2.1
  have ed (b) := (hz b).2.2
  have ne : (z false (2*r)).1 ≠ (z true (2*r)).1 := by
    rw [ed,ed]
    exact fun e => Bool.false_ne_true (ai e)
  have f := hit (r:=(r:ℤ)) ha hs (by rw [beg,beg]) (by rw [beg,beg])
      (by intro i u; simp [beg,tag,u]) ne
  have e := hit (z:=fun b => z (!b)) (T:=fun _ => 2*r) (r:=(r:ℤ))
      (fun b => ha (!b)) (fun b => hs (!b)) (by rw [beg,beg]) (by rw [beg,beg])
      (by intro i u; simp [beg,tag,u]) ne.symm
  have dx (b) (t) (ht : t ≤ 2*r) :
      (z b t).2.1 = if t ≤ r then (t:ℤ) else 2*r-(t:ℤ) := by
    have a : ∃ u ≤ 2*r, (z b u).2.1 = r := by cases b;exact f;exact e
    obtain ⟨u,l,p⟩ := a
    have g := slope (ha b) (Nat.zero_le u) l
    have d := slope (ha b) l le_rfl
    have s := slope (ha b) (Nat.zero_le t) ht
    have v := slope (ha b) ht le_rfl
    rw [beg] at g s
    rw [ed] at d v
    dsimp only at g d s v
    split
    · have := slope (ha b) (show t ≤ u by omega) l;omega
    · have := slope (ha b) (show u ≤ t by omega) ht;omega
  exact dx


lemma frozen {z : ℕ → Z k} {T} (h : Run M z T) {a b} (l : a ≤ b) (u : b ≤ T) (x : ℤ)
    (off : ∀ i, a ≤ i → i < b → (z i).2.1 ≠ x) : (z b).2.2 x = (z a).2.2 x := by
  induction b,l using Nat.le_induction with
  | base => rfl
  | succ i l ih =>
    obtain ⟨_,_,_,_,e⟩ := move (h i u)
    simp only [e,if_neg (off i l (by omega)).symm,ih (by omega) (fun j a b => off j a (by omega))]

structure Pattern (r : ℕ) (M : Mach k) (q : Fin k) (A : Bool → Fin k)
    (p : ℕ → Fin k) (w : ℕ → Bool) (R : Bool → ℕ → Fin k) : Prop where
  start : p 0 = q
  halt : ∀ b, R b 0 = A b ∧ op M (A b) false = none
  first : w 0 = false
  out : ∀ i < r, op M (p i) (decide (i+1=r)) = some (w i,true,p (i+1))
  turn : ∀ b, op M (p r) b = some (b,false,R b (r-1))
  back : ∀ b i, 0 < i → i < r → op M (R b i) (w i) = some (decide (i+1=r),false,R b (i-1))

end WalkProbe

namespace WalkProbe
variable {k r : ℕ} {M : Mach k} {q : Fin k} {A : Bool → Fin k}
def Trip (r : ℕ) (M : Mach k) (q : Fin k) (A : Bool → Fin k) (ro : Bool) (b : Bool) :=
  ∃ z : ℕ → Z k, (Run M z (2*r) ∧ step M (z (2*r)) = none) ∧ z 0 = (q,0,tag r b) ∧
    z (2*r) = (A b,0,tag r b) ∧ (ro = true → ∀ t ≤ 2*r, (z t).2.2 = tag r b)
lemma extract {ro} (hr : 3 ≤ r) (inj : Function.Injective A) (h : ∀ b, Trip r M q A ro b) :
    ∃ p w R, Pattern r M q A p w R ∧ (ro = true → ∀ i, i+1 < r → w i = false) := by
  choose z hz using h
  have dx := geo M q A inj z (fun b => ⟨(hz b).1,(hz b).2.1,(hz b).2.2.1⟩)
  have run (b) := (hz b).1.1
  have beg (b) := (hz b).2.1
  have ed (b) := (hz b).2.2.1
  let p (i) := (z false i).1
  let R (b) (i) := (z b (2*r-i)).1
  let w (i : ℕ) := (z false (2*r-i)).2.2 i
  have fw (b i) (l : i ≤ r) : (z b i).2.1 = i := by rw [dx _ _ (by omega),if_pos l]
  have bw (b i) (l : i ≤ r) : (z b (2*r-i)).2.1 = i := by
    rw [dx _ _ (by omega)];split <;> omega
  have see (b i) (l : i ≤ r) : (z b i).2.2 (z b i).2.1 = tag r b i := by
    rw [fw _ _ l,frozen (run b) (Nat.zero_le i) (by omega) _ (by
      intro j _ hj;rw [fw _ _ (by omega)];omega),beg]
  have out (b i) (l : i < r) :
      op M (z b i).1 (decide (i+1=r)) = some ((z b (2*r-i)).2.2 i,true,(z b (i+1)).1) := by
    obtain ⟨v,d,a,x,g⟩ := move (run b i (by omega))
    rw [fw _ _ l,fw _ _ l.le] at x
    have hd : d = true := by split at x <;> first | assumption | omega
    have u := frozen (run b) (show i+1 ≤ 2*r-i by omega) (by omega) (i:ℤ) (by
      intro j lo hi;rw [dx _ _ (by omega)];split <;> omega)
    rw [g,fw _ _ l.le] at u
    simp only [if_true] at u
    have v' : tag r b i = decide (i+1=r) := by
      simp [tag,l.ne,show ((i:ℤ)+1=r) = (i+1=r) from propext (by omega)]
    unfold read at a
    rw [see _ _ l.le,v',hd] at a
    rw [u]
    exact a
  have ctrl (b i) (l : i ≤ r) : (z b i).1 = p i := by
    induction i with
    | zero => simp [p,beg]
    | succ i ih =>
      have e := out b i l
      rw [ih (by omega),show p i = (z false i).1 from rfl,out false i l] at e
      exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj e)).2).2.symm
  have bit (b i) (l : i < r) : (z b (2*r-i)).2.2 i = w i := by
    have e := out b i l
    rw [ctrl _ _ l.le,show p i = (z false i).1 from rfl,out false i l] at e
    exact (Prod.mk.inj (Option.some.inj e)).1.symm
  have ret (b i) (lo : 0 < i) (l : i ≤ r) :
      read M (z b (2*r-i)) = some (tag r b i,false,R b (i-1)) := by
    let t := 2*r-i
    have s : t+1 = 2*r-(i-1) := by unfold t;omega
    have v : t < 2*r := by unfold t;omega
    obtain ⟨w,d,a,x,g⟩ := move (run b t v)
    have atx : (z b t).2.1 = i := bw _ _ l
    rw [atx,s,bw _ _ (by omega)] at x
    have hd : d = false := by cases d; rfl; simp at x; omega
    have u := frozen (run b) (show t+1 ≤ 2*r from v) le_rfl (i:ℤ) (by
      intro j lo hi;rw [dx _ _ (by omega)];unfold t at *;split <;> omega)
    rw [ed,g,atx] at u
    change tag r b i = _ at u
    simp only [if_true] at u
    rw [hd,s] at a
    rw [u]
    exact a
  refine ⟨p,w,R,⟨by simp [p,beg],?_,?_,out false,?_,?_⟩,?_⟩
  · intro b
    have e := (hz b).1.2
    simp [step,read,ed,tag,show (0:ℤ) ≠ r by omega,show (1:ℤ) ≠ r by omega] at e
    exact ⟨by simp [R,ed],e⟩
  · simp [w,ed,tag,show (0:ℤ) ≠ r by omega,show (1:ℤ) ≠ r by omega]
  · intro b
    have e := ret b r (by omega) le_rfl
    rw [show 2*r-r=r by omega] at e
    unfold read at e
    rw [see b r le_rfl,ctrl b r le_rfl,show tag r b r = b by simp [tag]] at e
    exact e
  · intro b i lo hi
    have e := ret b i lo hi.le
    change op M (R b i) ((z b (2*r-i)).2.2 (z b (2*r-i)).2.1) = _ at e
    rw [bw _ _ hi.le,bit _ _ hi,show tag r b i = decide (i+1=r) by
      simp [tag,hi.ne,show ((i:ℤ)+1=r) = (i+1=r) from propext (by omega)]] at e
    exact e
  intro eq i hi
  unfold w
  rw [(hz false).2.2.2 eq _ (by omega)]
  simp [tag,show (i:ℤ)+1 ≠ r by omega]

end WalkProbe


namespace WalkProbe
variable {k r : ℕ} {M : Mach k} {q : Fin k} {A : Bool → Fin k}
variable {p : ℕ → Fin k} {w : ℕ → Bool} {R : Bool → ℕ → Fin k}

lemma six (a b c d e f : Fin k)
    (h : [a,b,c,d,e,f].Nodup) : 6 ≤ k := by
  have u := Finset.card_le_univ [a,b,c,d,e,f].toFinset
  rw [List.toFinset_card_of_nodup h,Fintype.card_fin] at u
  exact u

lemma rb (P : Pattern r M q A p w R) (inj : Function.Injective A) (i) (l : i < r) :
    R false i ≠ R true i := by
  induction i with
  | zero =>
    rw [(P.halt _).1,(P.halt _).1]
    exact fun e => Bool.false_ne_true (inj e)
  | succ i ih =>
    intro e
    have a := P.back false (i+1) (by omega) l
    rw [e,P.back true _ (by omega) l] at a
    exact ih (by omega) (Prod.mk.inj (Prod.mk.inj (Option.some.inj a)).2).2.symm

lemma scratch (P : Pattern r M q A p w R) (hr : k+2 ≤ r) :
    ∃ i, i+1 < r ∧ w i = true := by
  by_contra! h
  have op0 (i : ℕ) (u : i+1 ≤ k) :
      op M (R false (i+1)) false = some (false,false,R false i) := by
    have e := P.back false (i+1) (by omega) (by omega)
    simpa [h _ (by omega : i+1+1 < r),show i+1+1 ≠ r by omega] using e
  have ne (i j : ℕ) (l : i < j) (u : j ≤ k) : R false i ≠ R false j := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        intro e
        have t := op0 j u
        rw [←e,(P.halt false).1,(P.halt false).2] at t
        contradiction
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        intro e
        have t := op0 i (by omega)
        rw [e,op0 j u] at t
        exact ih j (by omega) (by omega) (Prod.mk.inj (Prod.mk.inj (Option.some.inj t)).2).2.symm
  have inj : Function.Injective (fun i : Fin (k+1) => R false i.val) := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (ne _ _ l (by omega) e).elim
    · exact Fin.ext l
    · exact (ne _ _ l (by omega) e.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

lemma lower (P : Pattern r M q A p w R) (inj : Function.Injective A)
    (hr : k+2 ≤ r) (hp : 3 ≤ r) : 6 ≤ k := by
  obtain ⟨j,u,g⟩ := scratch P hr
  have c : A false ≠ A true := fun e => Bool.false_ne_true (inj e)
  have c₀ := (P.halt false).2
  have c₁ := (P.halt true).2
  have p₀ : op M (p 0) false = some (false,true,p 1) := by
    simpa [P.first,show 1 ≠ r by omega] using P.out 0 (by omega)
  have p₁ : op M (p j) false = some (true,true,p (j+1)) := by
    simpa [g,u.ne] using P.out j (by omega)
  by_contra hn
  have full (i) (l : 0 < i) (h : i < r) : w i = true := by
    by_contra! z
    have d := rb P inj i h
    have a := P.back false i l h
    have b := P.back true i l h
    rw [Bool.eq_false_of_not_eq_true z] at a b
    apply hn
    apply six (p 0) (p j) (A false) (A true) (R false i) (R true i)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
    repeat' constructor
    all_goals grind
  let x := r-1
  let y := x-1
  have ux : 0 < x := by unfold x;omega
  have uy : 0 < y := by unfold y x;omega
  have lx : x+1=r := by unfold x;omega
  have ly : y+1=x := by unfold y;omega
  have a : op M (p x) true = some (true,true,p r) := by
    simpa [full x ux (by omega),lx] using P.out x (by omega)
  have h (b) : op M (R b x) true = some (true,false,R b y) := by
    simpa [full x ux (by omega),lx,y] using P.back b x ux (by omega)
  have l (b) : op M (R b y) true = some (false,false,R b (y-1)) := by
    simpa [full y uy (by omega),show y+1 ≠ r by omega] using P.back b y uy (by omega)
  have h₀ := h false
  have h₁ := h true
  have l₀ := l false
  have l₁ := l true
  have t : op M (p r) true = some (true,false,R true x) := P.turn _
  have d := rb P inj x (by omega)
  have e := rb P inj y (by omega)
  apply hn
  apply six (p x) (p r) (R false x) (R true x) (R false y) (R true y)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true,not_or]
  repeat' constructor
  all_goals grind

end WalkProbe


namespace WalkProbe
variable {k r : ℕ} {M : Mach k} {q : Fin k} {A : Bool → Fin k}
variable {p : ℕ → Fin k} {w : ℕ → Bool} {R : Bool → ℕ → Fin k}

lemma realize (P : Pattern r M q A p w R) (hr : 3 ≤ r) (b : Bool) :
    Trip r M q A false b := by
  let f := tag r b
  let B (i : ℕ) (x : ℤ) := if 0 ≤ x ∧ x < i then w x.toNat else f x
  let z : ℕ → Z k := fun t =>
    if t ≤ r then (p t,t,B t) else (R b (2*r-t),((2*r-t:ℕ):ℤ),B (2*r-t+1))
  have base (i : ℕ) (l : i ≤ 1) : B i = f := by
    funext x
    unfold B
    split
    · rw [show x = 0 by omega,Int.toNat_zero,P.first]
      simp [f,tag,show (0:ℤ) ≠ r by omega,show (1:ℤ) ≠ r by omega]
    rfl
  have seen (i : ℕ) (l : i < r) : B i i = decide (i+1=r) := by
    simp [B,f,tag,l.ne,show ((i:ℤ)+1=r) = (i+1=r) from propext (by omega)]
  have fin : z (2*r) = (A b,0,f) := by
    simp [z,show ¬ 2*r ≤ r by omega,base 1 le_rfl,(P.halt _).1]
  refine ⟨z,⟨?_,?_⟩,by simp [z,P.start,base 0 (by omega),f],fin,by simp⟩
  · intro t u
    rcases lt_trichotomy t r with l|l|l
    · have g : (fun x : ℤ => if x = t then w t else B t x) = B (t+1) := by
        funext x
        by_cases e : x = t
        · subst x;simp [B]
        simp only [if_neg e,B,show (0 ≤ x ∧ x < (((t+1):ℕ):ℤ)) = (0 ≤ x ∧ x < t) from propext (by omega)]
      have a : read M (z t) = some (w t,true,p (t+1)) := by
        rw [show z t = (p t,(t:ℤ),B t) by simp [z,l.le]]
        change op M (p t) (B t t) = _
        rw [seen _ l,P.out t l]
      rw [step,a]
      simp only [z,if_pos l.le,if_pos (show t+1 ≤ r from l),Option.map_some,ite_true,g,
        Nat.cast_add,Nat.cast_one]
    · subst t
      have y : B r r = b := by simp [B,f,tag]
      have g : (fun i : ℤ => if i = (r:ℤ) then b else B r i) = B r := by funext i;split <;> grind
      rw [show z r = (p r,(r:ℤ),B r) by simp [z],
          show z (r+1) = (R b (r-1),((r-1:ℕ):ℤ),B r) by
            simp [z,show 2*r-(r+1) = r-1 by omega,show r-1+1=r by omega]]
      have a : read M (p r,(r:ℤ),B r) = some (b,false,R b (r-1)) := by
        change op M (p r) (B r r) = _
        rw [y,P.turn]
      simp only [step,a,Option.map_some,Bool.false_eq_true,↓reduceIte,g,show ((r-1:ℕ):ℤ) = r+ (-1) by omega]
    · let j := 2*r-t
      have pos : 0 < j := by unfold j;omega
      have jl : j < r := by unfold j;omega
      have g : (fun i : ℤ => if i = j then decide (j+1=r) else B (j+1) i) = B j := by
        funext i
        by_cases e : i = j
        · subst i;rw [if_pos rfl,seen _ jl]
        simp only [if_neg e,B,show (0 ≤ i ∧ i < (((j+1):ℕ):ℤ)) = (0 ≤ i ∧ i < j) from propext (by omega)]
      have tr : read M (z t) = some (decide (j+1=r),false,R b (j-1)) := by
        rw [show z t = (R b j,(j:ℤ),B (j+1)) by simp [z,not_le.mpr l,j]]
        change op M (R b j) (B (j+1) j) = _
        rw [show B (j+1) j = w j by simp [B],P.back _ _ pos jl]
      have y : z (t+1) = (R b (j-1),((j-1:ℕ):ℤ),B j) := by
        simp [z,show ¬ t+1 ≤ r by omega,show 2*r-(t+1) = j-1 by unfold j;omega,show j-1+1=j by omega]
      rw [y,step,tr,show z t = (R b j,(j:ℤ),B (j+1)) by simp [z,not_le.mpr l,j]]
      simp only [Bool.false_eq_true,↓reduceIte,Option.map_some,g,show ((j-1:ℕ):ℤ) = j+ (-1) by omega]
  · have u := (P.halt b).2
    unfold op at u
    simp [step,fin,read,f,tag,show (0:ℤ) ≠ r by omega,show (1:ℤ) ≠ r by omega] 
    simpa using u

end WalkProbe

open WalkProbe
theorem Conjectures.Goldbach.TmUnmarkedOriginUniformProbe : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let uniform := fun (k : ℕ) (ro : Bool) =>
      ∃ (M : Machine k) (q : Fin k) (ans : Bool → Fin k),
        Function.Injective ans ∧ ∀ (n : ℕ) (b : Bool), 1 ≤ n →
          let State := Fin k × ℤ × (ℤ → Bool)
          let stepAt := fun c : State =>
            let x := c.2.1
            let f := c.2.2
            let row := M c.1
            ((if f x then row.2 else row.1)).map fun (w, right, q) =>
              (q, x + (if right then (1 : ℤ) else -1),
                fun i : ℤ => if i = x then w else f i)
          let valid := fun (z : ℕ → State) (T : ℕ) =>
            (∀ t : ℕ, t < T → stepAt (z t) = some (z (t + 1))) ∧
            stepAt (z T) = none
          let f := fun x : ℤ => if x = (n : ℤ)+2 then b else decide (x = (n : ℤ)+1)
          ∃ z : ℕ → State, valid z (2*(n+2)) ∧ z 0 = (q,0,f) ∧
            z (2*(n+2)) = (ans b,0,f) ∧
            (ro = true → ∀ t, t ≤ 2*(n+2) → (z t).2.2 = f)
    ∀ k : ℕ, (uniform k false ↔ 6 ≤ k) ∧ ¬ uniform k true) := by
  intro _ _ _ _ uniform k
  have cv (n : ℕ) (b : Bool) :
      (fun x : ℤ => if x = (n:ℤ)+2 then b else decide (x = (n:ℤ)+1)) = tag (n+2) b := by
    funext x
    simp only [tag,Nat.cast_add,Nat.cast_ofNat,show (x+1=(n:ℤ)+2) = (x=(n:ℤ)+1) from propext (by omega)]
  have necessary (ro) (h : uniform k ro) : 6 ≤ k ∧ ro ≠ true := by
    obtain ⟨M,q,A,inj,e⟩ := h
    have ok (b) : Trip (k+1+2) M q A ro b := by
      have h' := e (k+1) b (by omega)
      dsimp only at h'
      rw [cv] at h'
      exact h'
    obtain ⟨p,w,R,P,rest⟩ := WalkProbe.extract (by omega) inj ok
    obtain ⟨i,hi,eq⟩ := scratch P (by omega)
    exact ⟨lower P inj (by omega) (by omega),fun u => by simp [rest u i hi] at eq⟩
  refine ⟨⟨fun h => (necessary false h).1,?_⟩,fun h => (necessary true h).2 rfl⟩
  intro hk
  obtain ⟨a⟩ : Nonempty (Fin 6 ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simpa)
  let A (b : Bool) := if b then a 5 else a 4
  let h (b : Bool) := if b then a 3 else a 0
  let rule : Fin 6 → Option (Move k) × Option (Move k) :=
    ![(some (false,true,a 1),some (true,false,a 4)),
      (some (true,true,a 1),some (true,true,a 2)),
      (some (false,false,a 0),some (true,false,a 3)),
      (none,some (true,false,a 5)),
      (none,some (false,false,a 4)),(none,some (false,false,a 5))]
  let M : Mach k := Function.extend a rule (fun _ => (none,none))
  have tab (i) : M (a i) = rule i := a.injective.extend_apply _ _ _
  refine ⟨M,a 0,A,?_,?_⟩
  · intro b c eq
    cases b <;> cases c <;> simp [A,a.injective.eq_iff] at eq ⊢
  intro n b hn
  dsimp only
  rw [cv]
  let r := n+2
  let p (i : ℕ) := if i = 0 then a 0 else if i = r then a 2 else a 1
  let R (b : Bool) (i : ℕ) := if i+1=r then h b else A b
  let w (i : ℕ) := decide (i ≠ 0)
  have hr : 3 ≤ r := by unfold r;omega
  apply realize (q:=a 0) (p:=p) (w:=w) (R:=R) _ hr
  constructor
  · rfl
  · intro c
    constructor
    · simp [R,show 1 ≠ r by omega]
    cases c <;> simp [op,A,tab,rule]
  · rfl
  · intro i l
    by_cases e : i = 0
    · subst i; simp [p,op,w,show 1 ≠ r by omega,tab,rule]
    by_cases u : i+1=r
    · simp [p,op,w,u,e,l.ne,tab,rule,show r ≠ 0 by omega]
    simp [p,op,w,u,e,l.ne,tab,rule]
  · intro c
    cases c <;> simp [p,R,op,h,tab,rule,show r ≠ 0 by omega,show r-1+1=r by omega]
  intro c i lo hi
  by_cases e : i+1=r <;> cases c <;>
    simp [R,h,A,op,w,tab,rule,e,lo.ne',show i-1+1≠r by omega]
