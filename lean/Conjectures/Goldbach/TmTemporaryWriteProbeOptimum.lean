import Mathlib
/- The transition, travel and no-repeat lemmas adapt our argument for
TmProbeBackstepStateTradeoff. Exact-time return here forces both legs.
During a writable outward scan, mark the positive interior positions.
This permits a two-state countdown on return, with the bit in the state. -/
namespace ExactProbe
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

end ExactProbe

namespace ExactProbe
variable {k n : ℕ} {M : Mach k} {z : ℕ → Z k}
def Fresh (z : ℕ → Z k) (t : ℕ) := ∀ a < t, (z a).2.1 < (z t).2.1

lemma blank (h : Run M z n) (b : ∀ i, (z 0).2.2 i = false)
    {t} (ht : t ≤ n) (p : Fresh z t) : read M (z t) = (M (z t).1).1 := by
  have aux (a : ℕ) (l : a ≤ t) : (z a).2.2 (z t).2.1 = false := by
    induction a with
    | zero => exact b _
    | succ a ih =>
      obtain ⟨w,d,_,_,eq⟩ := move (h a (by omega))
      simp only [eq,if_neg (p a l).ne',ih (by omega)]
  simp [read,aux t le_rfl]

lemma noRep (h : Run M z n) (b : ∀ i, (z 0).2.2 i = false)
    (endp : (z n).2.1 = 0) {i j : ℕ}
    (lt : i < j) (le : j ≤ n) (a : 0 ≤ (z i).2.1) (f : Fresh z i)
    (d : (z j).2.1 + i = (z i).2.1 + j) (eq : (z i).1 = (z j).1) : False := by
  have pump (t : ℕ) (l : i ≤ t) (r : t ≤ n) :
      (z t).2.1 + i = (z i).2.1 + t ∧
      (j ≤ t → (z (i+(t-j))).1 = (z t).1) := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases e : t ≤ j
      · have h₁ := slope h l r
        have h₂ := slope h e le
        refine ⟨by omega,fun hj => ?_⟩
        rw [show t = j by omega, Nat.sub_self,Nat.add_zero,eq]
      obtain _|u := t
      · omega
      have hu := ih u (by omega) (by omega) (by omega)
      let v := i+(u-j)
      have hv : v < u := by unfold v; omega
      have fr (s : ℕ) (ls : i ≤ s) (rs : s ≤ u) : Fresh z s := by
        intro x hx
        have ss := (ih s (by omega) ls (by omega)).1
        rcases lt_or_ge x i with l'|l'
        · have := f x l'; omega
        have := (ih x (by omega) l' (by omega)).1
        omega
      obtain ⟨w,d₁,q₁,x₁,_⟩ := move (h v (by omega))
      obtain ⟨w',d₂,q₂,x₂,_⟩ := move (h u r)
      have ls : i ≤ v := Nat.le_add_right _ _
      rw [blank h b (by omega) (fr _ ls hv.le),hu.2 (by omega)] at q₁
      rw [blank h b (by omega) (fr _ (by omega) le_rfl)] at q₂
      rw [q₁] at q₂
      obtain ⟨_,hd,hq⟩ := Prod.mk.inj (Option.some.inj q₂) |>.imp_right Prod.mk.inj
      have p := (ih v (by omega) ls (by omega)).1
      have q := (ih (v+1) (by omega) (by omega) (by omega)).1
      rw [hd] at x₁
      refine ⟨by omega,fun _ => ?_⟩
      rw [show i+(u.succ-j) = v+1 by unfold v;omega,hq]
  have := (pump n (by omega) le_rfl).1
  omega

end ExactProbe

namespace ExactProbe

def src (r : ℕ) (b : Bool) (x : ℤ) := if x = (r:ℤ) then b else false
def Probe (r k : ℕ) (ro : Bool) :=
  ∃ (M : Mach k) (q : Fin k) (ans : Bool → Fin k),
    Function.Injective ans ∧ ∀ b, ∃ z : ℕ → Z k, (Run M z (2*r) ∧ step M (z (2*r)) = none) ∧
      z 0 = (q,0,src r b) ∧ z (2*r) = (ans b,0,src r b) ∧
      (ro = true → ∀ t, t ≤ 2*r → (z t).2.2 = src r b)

lemma chain {k : ℕ} {M : Mach k} (x : ℕ → Z k) (u : ℕ) (h : Run M x u)
    (s : step M (x u) = none) {v} (l : v ≤ u)
    (e : ∀ t, v ≤ t → t ≤ u → read M (x t) = (M (x t).1).1) :
    ∀ (y : ℕ → Z k) (w : ℕ), Run M y w → step M (y w) = none →
    ∀ j, j ≤ w → (∀ t, j ≤ t → t ≤ w → read M (y t) = (M (y t).1).1) →
    (x v).1 = (y j).1 → u-v = w-j ∧ (x u).1 = (y w).1 := by
  intro y w r p j a b eq
  have sync (i : ℕ) (hu : v+i ≤ u) (hw : j+i ≤ w) :
      (x (v+i)).1 = (y (j+i)).1 ∧ read M (x (v+i)) = read M (y (j+i)) := by
    suffices f : (x (v+i)).1 = (y (j+i)).1 from
      ⟨f,by rw [e _ (by omega) hu,b _ (by omega) hw,f]⟩
    induction i with
    | zero => exact eq
    | succ i ih =>
      have g : read M (x (v+i)) = read M (y (j+i)) := by
        rw [e _ (by omega) (by omega),b _ (by omega) (by omega),ih (by omega) (by omega)]
      obtain ⟨_,_,p₁,_⟩ := move (h (v+i) hu)
      obtain ⟨_,_,p₂,_⟩ := move (r (j+i) hw)
      rw [p₁,p₂] at g
      exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj g)).2).2
  let i := min (u-v) (w-j)
  have li : v+i ≤ u := by unfold i;omega
  have lj : j+i ≤ w := by unfold i;omega
  obtain ⟨m,n⟩ := sync i li lj
  by_cases c : v+i < u
  · obtain ⟨_,_,t,_⟩ := move (h _ c)
    rw [show j+i=w by unfold i at *;omega,t] at n
    simp [step,←n] at p
  by_cases d : j+i < w
  · obtain ⟨_,_,t,_⟩ := move (r _ d)
    rw [show v+i=u by omega,t] at n
    simp [step,n] at s
  rw [show v+i=u by omega,show j+i=w by omega] at m
  exact ⟨by omega,m⟩

lemma lowOpt {r k : ℕ} {ro : Bool} (hr : 1 ≤ r) (h : Probe r k ro) :
    (if ro then 3*r+1 else r+3) ≤ k := by
  obtain ⟨M,q,A,ai,g⟩ := h
  choose z hz using g
  have ha (b) : Run M (z b) (2*r) := (hz b).1.1
  have hs (b) : step M (z b (2*r)) = none := (hz b).1.2
  have beg (b) := (hz b).2.1
  have ed (b) := (hz b).2.2.1
  have ne : (z false (2*r)).1 ≠ (z true (2*r)).1 := by
    rw [ed,ed]
    exact fun e => Bool.false_ne_true (ai e)
  have f := hit (r:=(r:ℤ)) ha hs (by rw [beg,beg]) (by rw [beg,beg])
      (by intro i u; simp [beg,src,u]) ne
  have e := hit (z:=fun b => z (!b)) (T:=fun _ => 2*r) (r:=(r:ℤ))
      (fun b => ha (!b)) (fun b => hs (!b)) (by rw [beg,beg]) (by rw [beg,beg])
      (by intro i u; simp [beg,src,u]) ne.symm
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
  cases ro with
  | false =>
    have blank0 (i) : (z false 0).2.2 i = false := by simp [beg,src]
    have end0 : (z false (2*r)).2.1 = 0 := by simp [ed]
    have fresh (i : Fin (r+1)) : Fresh (z false) i.val := by
      intro t lt
      rw [dx _ _ (by omega),dx _ _ (by omega),if_pos (by omega),if_pos (by omega)]
      omega
    let p := fun i : Fin (r+1) => (z false i.val).1
    have diff {i j : Fin (r+1)} (l : i < j) (e : p i = p j) : False := by
      apply noRep (ha false) blank0 end0 (show i.val < j.val from l) (by omega)
        _ (fresh i) _ e
      · rw [dx _ _ (by omega),if_pos (by omega)];omega
      rw [dx _ _ (by omega),dx _ _ (by omega),if_pos (by omega),if_pos (by omega)]
      omega
    have pi : Function.Injective p := by
      intro i j e
      rcases lt_trichotomy i j with s|s|s
      · exact (diff s e).elim
      · exact s
      · exact (diff s e.symm).elim
    have pa (i : Fin (r+1)) (b) : p i ≠ A b := by
      intro u
      obtain ⟨_,_,e,_⟩ := move (ha false i.val (by omega))
      rw [blank (ha false) blank0 (by omega) (fresh i),show (z false i.val).1 = A b from u] at e
      have a := hs b
      simp [step,read,ed,src,show (0:ℤ) ≠ r by omega,e] at a
    have inj : Function.Injective (Sum.elim p A) := by
      rintro (i|i) (j|j) e
      · exact congrArg Sum.inl (pi e)
      · exact (pa i j e).elim
      · exact (pa j i e.symm).elim
      · exact congrArg Sum.inr (ai e)
    simpa using Fintype.card_le_of_injective _ inj
  | true =>
    have see (b : Bool) (t) (l : b = false ∨ r < t) (u : t ≤ 2*r) :
        read M (z b t) = (M (z b t).1).1 := by
      unfold read
      rw [(hz b).2.2.2 rfl t u]
      rcases l with rfl|l
      · simp [src]
      simp [src,dx b t u,if_neg (not_le.mpr l),show 2*(r:ℤ)-t ≠ r by omega]
    let p := fun i : Fin (2*r+1) => (z false i.val).1
    let o := fun i : Fin r => (z true (r+1+i.val)).1
    have pi : Function.Injective p := by
      intro i j e
      have := (chain (z false) _ (ha false) (hs false) (show i.val ≤ 2*r by omega)
         (fun t _ => see _ t (.inl rfl)) _ _ (ha false) (hs false) j.val (by omega)
         (fun t _ => see _ t (.inl rfl)) e).1
      exact Fin.ext (by omega)
    have oi : Function.Injective o := by
      intro i j e
      have := (chain (z true) _ (ha true) (hs true) (show r+1+i.val ≤ 2*r by omega)
         (fun t l => see _ t (.inr (by omega))) _ _ (ha true) (hs true) (r+1+j.val) (by omega)
         (fun t l => see _ t (.inr (by omega))) e).1
      exact Fin.ext (by omega)
    have po (i j) : p i ≠ o j := by
      intro e
      exact ne (chain (z false) _ (ha false) (hs false) (show i.val ≤ 2*r by omega)
         (fun t _ => see _ t (.inl rfl)) _ _ (ha true) (hs true) (r+1+j.val) (by omega)
         (fun t l => see _ t (.inr (by omega))) e).2
    have inj : Function.Injective (Sum.elim p o) := by
      rintro (i|i) (j|j) e
      · exact congrArg Sum.inl (pi e)
      · exact (po i j e).elim
      · exact (po j i e.symm).elim
      · exact congrArg Sum.inr (oi e)
    have := Fintype.card_le_of_injective _ inj
    simp at this ⊢
    omega

end ExactProbe

namespace ExactProbe

lemma highOpt {r k : ℕ} {ro : Bool} (hr : 1 ≤ r) (hk : (if ro then 3*r+1 else r+3) ≤ k) :
    Probe r k ro := by
  let d := if ro then r else 1
  have dp : 0 < d := by unfold d; split <;> omega
  let U := Fin (r+1) ⊕ Bool × Fin d
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α:=U) (β:=Fin k) (by
    cases ro <;> simp [U,d] at * <;> omega)
  let p (i : ℕ) := a (.inl ⟨i % (r+1),Nat.mod_lt _ (by omega)⟩)
  let ret (b : Bool) (i : ℕ) := a (.inr (b,⟨i % d,Nat.mod_lt _ dp⟩))
  let W (i : ℕ) := !ro && decide (0 < i)
  let rule : U → (Option (Move k) × Option (Move k)) := fun s => match s with
    | .inl i =>
      if i.val = r then (some (false,false,ret false (r-1)),some (true,false,ret true (r-1)))
      else (some (W i.val,true,p (i.val+1)),none)
    | .inr (b,i) =>
      (if i.val = 0 then none else some (false,false,ret b (i.val-1)),some (false,false,ret b 0))
  let M : Mach k := Function.extend a rule (fun _ => (none,none))
  have tab (i) : M (a i) = rule i := a.injective.extend_apply _ _ _
  let ans := fun b => ret b 0
  have pi (i) (h : i ≤ r) : M (p i) =
      if i = r then (some (false,false,ret false (r-1)),some (true,false,ret true (r-1)))
      else (some (W i,true,p (i+1)),none) := by
    simp [p,tab,rule,Nat.mod_eq_of_lt (show i < r+1 by omega)]
  have ri (b) (i) (h : i < r) : M (ret b i) =
      (if ro = true ∧ i ≠ 0 then some (false,false,ret b (i-1)) else none, some (false,false,ret b 0)) := by
    simp only [ret,tab,rule]
    cases e : ro
    · simp [d,e,Nat.mod_one]
    · simp [d,e,Nat.mod_eq_of_lt h]
  refine ⟨M,p 0,ans,?_,?_⟩
  · intro b c e
    exact (Prod.mk.inj (Sum.inr.inj (a.injective e))).1
  intro b
  let B (i : ℕ) (x : ℤ) :=
    if x = r then b else (!ro && decide (0 < x ∧ x < (i:ℤ)))
  have B0 : B 0 = src r b := by
    funext x
    have h : ¬(0 < x ∧ x < ((0:ℕ):ℤ)) := by omega
    simp only [B,src,h,decide_false,Bool.and_false,Nat.cast_one]
  have B1 : B 1 = src r b := by
    funext x
    have h : ¬(0 < x ∧ x < 1) := by omega
    simp only [B,src,h,decide_false,Bool.and_false,Nat.cast_one]
  let z : ℕ → Z k := fun t =>
    if t ≤ r then (p t,t,B t)
    else (ret b (2*r-t),((2*r-t:ℕ):ℤ),B (2*r-t+1))
  have fin : z (2*r) = (ans b,0,src r b) := by simp [z,show ¬2*r ≤ r by omega,B1,ans]
  refine ⟨z,⟨?_,?_⟩,by simp [z,B0],fin,?_⟩
  · intro t h
    rcases lt_trichotomy t r with l|l|l
    · have y : B t t = false := by simp [B,show (t:ℤ) ≠ r by omega]
      have g : (fun i : ℤ => if i = (t:ℤ) then W t else B t i) = B (t+1) := by
        funext i
        by_cases e : i = t
        · subst i;simp [B,W,show (t:ℤ) ≠ r by omega]
        rw [if_neg e]
        simp only [B,show (0 < i ∧ i < (((t+1):ℕ):ℤ)) = (0 < i ∧ i < t) from propext (by omega)]
      simp only [z,if_pos l.le,if_pos (show t+1 ≤ r from l),step,read,y,pi t l.le,
        if_neg l.ne,Bool.false_eq_true,↓reduceIte,Option.map_some,g,Nat.cast_add,Nat.cast_one]
    · subst t
      have y : B r r = b := by simp [B]
      have g : (fun i : ℤ => if i = (r:ℤ) then b else B r i) = B r := by
        funext i;split <;> grind
      rw [show z r = (p r,(r:ℤ),B r) by simp [z],
          show z (r+1) = (ret b (r-1),((r-1:ℕ):ℤ),B r) by
            simp [z,show 2*r-(r+1) = r-1 by omega,show r-1+1=r by omega]]
      simp only [step,read,pi r le_rfl,y,ite_true]
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte,Option.map_some,g,show ((r-1:ℕ):ℤ) = r+ (-1) by omega]
    · let j := 2*r-t
      have pos : 0 < j := by unfold j;omega
      have jl : j < r := by unfold j;omega
      have u : B (j+1) j = !ro := by simp [B,show (j:ℤ) ≠ r by omega,pos]
      have g : (fun i : ℤ => if i = (j:ℤ) then false else B (j+1) i) = B j := by
        funext i
        by_cases e : i = j
        · subst i;simp [B,show (j:ℤ) ≠ r by omega]
        simp only [if_neg e,B,show (0 < i ∧ i < (((j+1):ℕ):ℤ)) = (0 < i ∧ i < j) from propext (by omega)]
      have tr : read M (z t) = some (false,false,ret b (j-1)) := by
        rw [show z t = (ret b j,(j:ℤ),B (j+1)) by simp [z,not_le.mpr l,j]]
        simp only [read,ri b j jl,u]
        cases e : ro
        · simp [ret,d,e,Nat.mod_one]
        · simp [pos.ne']
      have y : z (t+1) = (ret b (j-1),((j-1:ℕ):ℤ),B j) := by
        simp [z,show ¬ t+1 ≤ r by omega,show 2*r-(t+1) = j-1 by unfold j;omega,show j-1+1=j by omega]
      rw [y,step,tr,show z t = (ret b j,(j:ℤ),B (j+1)) by simp [z,not_le.mpr l,j]]
      simp only [Bool.false_eq_true,↓reduceIte,Option.map_some,g,show ((j-1:ℕ):ℤ) = j+ (-1) by omega]
  · simp [fin,step,read,src,show (0:ℤ) ≠ r by omega,ans,ri b 0 hr]
  · intro h t _
    have c (i) : B i = src r b := by funext; simp [B,h,src]
    simp only [z]; split <;> simp [c]

end ExactProbe
open ExactProbe


theorem Conjectures.Goldbach.TmTemporaryWriteProbeOptimum : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let probe := fun (r k : ℕ) (ro : Bool) =>
      ∃ (M : Machine k) (q : Fin k) (ans : Bool → Fin k),
        Function.Injective ans ∧ ∀ b : Bool,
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
          let f := fun x : ℤ => if x = (r : ℤ) then b else false
          ∃ z : ℕ → State, valid z (2*r) ∧ z 0 = (q,0,f) ∧
            z (2*r) = (ans b,0,f) ∧
            (ro = true → ∀ t, t ≤ 2*r → (z t).2.2 = f)
    ∀ r k : ℕ, 1 ≤ r →
      (probe r k true ↔ 3*r + 1 ≤ k) ∧
      (probe r k false ↔ r + 3 ≤ k)) := by
  intro _ _ _ _ _ r k hr
  exact ⟨⟨lowOpt (ro:=true) hr, highOpt (ro:=true) hr⟩,
    ⟨lowOpt (ro:=false) hr,highOpt (ro:=false) hr⟩⟩
