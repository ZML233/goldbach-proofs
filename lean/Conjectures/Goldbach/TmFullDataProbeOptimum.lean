import Mathlib

/- Count reversible return histories with a padded input word and realize the optimal read-only machine. -/

section
namespace Full
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Row (k : ℕ) := Option (Move k) × Option (Move k)
abbrev Machine (k : ℕ) := Fin k → Row k
abbrev State (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
def stepAt {k : ℕ} (M : Machine k) (c : State k) : Option (State k) :=
          let x := c.2.1
          let f := c.2.2
          let row := M c.1
          ((if f x then row.2 else row.1)).map fun (w, right, q) =>
            (q, x + (if right then (1 : ℤ) else -1),
              fun i : ℤ => if i = x then w else f i)
def valid {k : ℕ} (M : Machine k) (z : ℕ → State k) (T : ℕ) :=
        (∀ t : ℕ, t < T → stepAt M (z t) = some (z (t + 1))) ∧
          stepAt M (z T) = none
def row {k : ℕ} (M : Machine k) (q : Fin k) (b : Bool) := if b then (M q).2 else (M q).1
def Runs {k : ℕ} (r : ℕ) (M : Machine k) (q : Fin k) (ans : Bool → Fin k)
    (z : (ℤ → Bool) → ℕ → State k) :=
    ∀ f, valid M (z f) (2*r) ∧ z f 0 = (q,0,f) ∧ z f (2*r) = (ans (f (r:ℤ)),0,f)
def Path {k : ℕ} (r : ℕ) (z : (ℤ → Bool) → ℕ → State k) :=
    ∀ (f : ℤ → Bool) (t : ℕ), t ≤ 2*r → (z f t).2.1 = (if t ≤ r then (t:ℤ) else (2*r:ℤ)-t)
def probe (r k : ℕ) (ro : Bool) :=
      ∃ (M : Machine k) (q : Fin k) (ans : Bool → Fin k),
        Function.Injective ans ∧ ∀ f : ℤ → Bool,
          ∃ z : ℕ → State k, valid M z (2*r) ∧ z 0 = (q,0,f) ∧
            z (2*r) = (ans (f (r : ℤ)),0,f) ∧
            (ro = true → ∀ t, t ≤ 2*r → (z t).2.2 = f)
end Full
end

section
namespace Full

private lemma speed {k : ℕ} {A : Machine k} {a b : State k} (h : stepAt A a = some b) :
    a.2.1 - 1 ≤ b.2.1 ∧ b.2.1 ≤ a.2.1 + 1 := by
  unfold stepAt at h
  obtain ⟨⟨w,d,q⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
  cases d <;> simp
  omega

private def equalOff {k : ℕ} (s : ℤ) (a b : State k) :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ ∀ i, i ≠ s → a.2.2 i = b.2.2 i

private lemma paired {k : ℕ} {A : Machine k} {a b c d : State k} {s : ℤ}
    (ha : stepAt A a = some c) (hb : stepAt A b = some d) (h : equalOff s a b)
    (hx : a.2.1 ≠ s) : equalOff s c d := by
  obtain ⟨hq,hi,hf⟩ := h
  dsimp only [stepAt] at ha hb
  obtain ⟨⟨w,r,q⟩,he,rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [hf _ hx,hi,hq] at he
  rw [he,Option.map_some,Option.some.injEq] at hb
  subst d
  refine ⟨rfl,by simp [hi],fun i h => ?_⟩
  simp only [hi,hf _ h]

variable {r k : ℕ} {M : Machine k} {q : Fin k} {ans : Bool → Fin k}
    {z : (ℤ → Bool) → ℕ → State k}

theorem path (hr : 1 ≤ r) (ha : Function.Injective ans) (h : Runs r M q ans z)
    (f : ℤ → Bool) (t : ℕ) (ht : t ≤ 2*r) :
    (z f t).2.1 = (if t ≤ r then (t:ℤ) else (2*r:ℤ) - t) := by
  let g := fun i : ℤ => if i = (r:ℤ) then !(f i) else f i
  have hh : ∃ j < 2*r, (z f j).2.1 = (r:ℤ) := by
    by_contra! hn
    have eq (i : ℕ) (hi : i ≤ 2*r) : equalOff r (z f i) (z g i) := by
      induction i with
      | zero =>
        rw [(h f).2.1,(h g).2.1]
        exact ⟨rfl,rfl,fun j hj => by simp [g,hj]⟩
      | succ i ih =>
        exact paired ((h f).1.1 i hi) ((h g).1.1 i hi) (ih (by omega)) (hn i hi)
    have he := (eq _ le_rfl).1
    rw [(h f).2.2,(h g).2.2] at he
    have hw := ha he
    change f r = g r at hw
    simp [g] at hw
  have bound (a i : ℕ) (hai : a ≤ i) (hi : i ≤ 2*r) :
      (z f i).2.1 - (z f a).2.1 ≤ (i:ℤ)-a ∧
      (z f a).2.1 - (z f i).2.1 ≤ (i:ℤ)-a := by
    induction i, hai using Nat.le_induction with
    | base => simp
    | succ i hai ih =>
      have := speed ((h f).1.1 i hi)
      specialize ih (by omega)
      omega
  have h0 : (z f 0).2.1 = 0 := by rw [(h f).2.1]
  have hend : (z f (2*r)).2.1 = 0 := by rw [(h f).2.2]
  obtain ⟨j,hj,he⟩ := hh
  have hj₁ := bound 0 j (by omega) hj.le
  have hj₂ := bound j _ hj.le le_rfl
  have hje : j = r := by omega
  subst j
  split
  next htr =>
    have ht₁ := bound 0 t (by omega) ht
    have ht₂ := bound t r htr (by omega)
    omega
  next htr =>
    have ht₁ := bound r t (by omega) ht
    have ht₂ := bound t _ ht le_rfl
    omega
end Full
end

section
namespace Full

lemma up_step {k : ℕ} (M : Machine k) (s q : Fin k) (f : ℤ → Bool) (x y : ℤ)
    (d : Bool)
    (hs : (if f x then (M s).2 else (M s).1) = some (f x,d,q))
    (hy : x + (if d then 1 else -1) = y) :
    stepAt M (s,x,f) = some (q,y,f) := by
  have hf : (fun i => if i=x then f x else f i) = f := by
    funext i
    by_cases h : i = x <;> simp [h]
  simp only [stepAt,hs,Option.map_some,hy,hf]

theorem upper {r k : ℕ} {ro : Bool} (hr : 1 ≤ r) (hc : 3*r + 1 ≤ k) : probe r k ro := by
  classical
  let S := Fin (r+1) ⊕ (Bool × Fin r)
  have hS : Fintype.card S ≤ Fintype.card (Fin k) := by
    simp only [S,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hS
  let ret := fun (b : Bool) (t : ℕ) => e (.inr (b,⟨min t (r-1),by omega⟩))
  let go := fun (t : ℕ) => e (.inl ⟨min t r,by omega⟩)
  let act : S → Bool → Option (Bool × Bool × Fin k) := fun u c => match u with
    | .inl t => if t.val < r then some (c,true,go (t.val+1)) else some (c,false,ret c (r-1))
    | .inr (b,t) => if t.val = 0 then none else some (c,false,ret b (t.val-1))
  let row := fun u => (act u false,act u true)
  let M : Machine k := Function.extend e row (fun _ => (none,none))
  have atE (u : S) (c : Bool) : (if c then (M (e u)).2 else (M (e u)).1) = act u c := by
    rw [show M (e u) = row u from e.injective.extend_apply _ _ _]
    cases c <;> rfl
  have atGo (t : ℕ) (ht : t < r) (c : Bool) :
      (if c then (M (go t)).2 else (M (go t)).1) = some (c,true,go (t+1)) := by
    unfold go
    rw [atE]
    simp [act,min_eq_left ht.le,ht,go]
  have atRet (b : Bool) (t : ℕ) (ht : t < r) (c : Bool) :
      (if c then (M (ret b t)).2 else (M (ret b t)).1) =
        if t = 0 then none else some (c,false,ret b (t-1)) := by
    unfold ret
    rw [atE]
    simp [act,min_eq_left (by omega : t ≤ r-1),ret]
  have turn (c : Bool) : (if c then (M (go r)).2 else (M (go r)).1) =
        some (c,false,ret c (r-1)) := by
    unfold go
    rw [atE]
    simp [act]
  refine ⟨M,go 0,fun b => ret b 0,?_,?_⟩
  · intro b c h
    have h' := e.injective h
    exact congrArg Prod.fst (Sum.inr.inj h')
  intro f
  let b := f r
  let z : ℕ → State k := fun t => if t ≤ r then (go t,(t:ℤ),f)
    else (ret b (2*r-t),((2*r-t:ℕ):ℤ),f)
  have last : z (2*r) = (ret b 0,0,f) := by simp [z,show ¬ 2*r ≤ r by omega]
  refine ⟨z,⟨?_,?_⟩,by simp [z],last,?_⟩
  · intro t ht
    rcases lt_trichotomy t r with h|h|h
    · simp only [z,ite_eq_left h.le,ite_eq_left (show t+1 ≤ r by omega)]
      exact up_step _ _ _ _ _ _ true (atGo t h _) (by simp)
    · subst t
      simp only [z,ite_eq_left le_rfl,ite_eq_right (by omega : ¬ r+1 ≤ r),
        show 2*r-(r+1)=r-1 by omega]
      exact up_step _ _ _ _ _ _ false (turn _) (by simp; omega)
    · simp only [z,ite_eq_right (by omega : ¬ t ≤ r),ite_eq_right (by omega : ¬ t+1 ≤ r)]
      refine up_step _ _ _ _ _ _ false ?_ ?_
      · rw [atRet b _ (by omega)]
        simp [show 2*r-t ≠ 0 by omega,Nat.sub_sub]
      · simp; omega
  · rw [last]
    simp only [stepAt,atRet b 0 hr,ite_true,Option.map_none]
  · intro _ t _
    unfold z
    split <;> rfl
end Full
end

section
namespace Full
variable {k r : ℕ} {M : Machine k} {q : Fin k} {ans : Bool → Fin k}
    {z : (ℤ → Bool) → ℕ → State k}
inductive Reads (M : Machine k) (W : ℕ → Bool) : ℕ → Fin k → ℕ → Fin k → (ℤ → Bool) → Prop where
  | halt {i a f} (h : ∀ b, row M a b = none) : Reads M W i a 0 a f
  | more {i q d a f q'} (h : row M q (W i) = some (f ((d:ℤ)+1),false,q'))
      (h' : Reads M W (i+1) q' d a f) : Reads M W i q (d+1) a f
theorem reads_unique {W : ℕ → Bool} {i d e : ℕ} {a b : Fin k} {f g : ℤ → Bool}
    (p : Reads M W i q d a f) (p' : Reads M W i q e b g) :
    d = e ∧ a = b ∧ ∀ j : ℕ, j < d → f ((j:ℤ)+1) = g ((j:ℤ)+1) := by
  induction p generalizing e b g with
  | halt h =>
    cases p' with
    | halt => exact ⟨rfl,rfl,by intros;omega⟩
    | more he => rw [h] at he; contradiction
  | @more i q d a f q' h p ih =>
    cases p' with
    | halt he => rw [he] at h; contradiction
    | more he pe =>
      rw [h] at he
      simp only [Option.some.injEq,Prod.mk.injEq] at he
      rcases he with ⟨hw,_,rfl⟩
      obtain ⟨rfl,rfl,hf⟩ := ih pe
      refine ⟨rfl,rfl,fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|h'
      · exact hw
      · exact hf j h'
theorem return_row (h : Runs r M q ans z) (hp : Path r z) (f : ℤ → Bool) (d : ℕ) (hd : d+1 ≤ r) :
    ∃ w, row M (z f (2*r-(d+1))).1 ((z f (2*r-(d+1))).2.2 ((d:ℤ)+1)) =
      some (w,false,(z f (2*r-d)).1) ∧
      (z f (2*r-d)).2.2 = fun y => if y = (d:ℤ)+1 then w else (z f (2*r-(d+1))).2.2 y := by
  have h1 : (z f (2*r-(d+1))).2.1 = (d:ℤ)+1 := by
    rw [hp f _ (by omega)];split <;> omega
  have h2 : (z f (2*r-d)).2.1 = (d:ℤ) := by
    rw [hp f _ (by omega)];split <;> omega
  have hs := (h f).1.1 (2*r-(d+1)) (by omega)
  rw [show 2*r-(d+1)+1 = 2*r-d by omega] at hs
  dsimp only [stepAt] at hs
  rw [h1] at hs
  unfold row
  cases hh : (if (z f (2*r-(d+1))).2.2 ((d:ℤ)+1) then (M (z f (2*r-(d+1))).1).2 else (M (z f (2*r-(d+1))).1).1) with
    | none => rw [hh] at hs;contradiction
    | some v =>
      obtain ⟨w,b,s⟩ := v

      rw [hh,Option.map_some,Option.some.injEq] at hs
      have hq : s = (z f (2*r-d)).1 := congrArg Prod.fst hs
      have hx : (d:ℤ)+1+(if b then (1:ℤ) else -1) = (z f (2*r-d)).2.1 := congrArg (fun c : State k => c.2.1) hs
      have hb : b = false := by cases b <;> simp at hx ⊢; omega
      rw [hb,hq] at hh
      exact ⟨w,by rw [hb,hq],(congrArg (fun c : State k => c.2.2) hs).symm⟩
end Full
end

section
namespace Full
variable {k r : ℕ} {M : Machine k} {q : Fin k} {ans : Bool → Fin k}
    {z : (ℤ → Bool) → ℕ → State k}
theorem rest (h : Runs r M q ans z) (hp : Path r z) (f : ℤ → Bool)
    (d : ℕ) (hd : d ≤ r) (x : ℤ) (hx : (d:ℤ) < x) :
    (z f (2*r-d)).2.2 x = f x := by
  induction d with
  | zero => rw [Nat.sub_zero,(h f).2.2]
  | succ d ih =>
    obtain ⟨w,_,hw⟩ := return_row h hp f d hd
    have e := ih (by omega) (by omega)
    rw [hw] at e
    simpa only [ite_eq_right (show ¬ x = (d:ℤ)+1 by omega)] using e
theorem rtag (h : Runs r M q ans z) (hp : Path r z) (hh : ∀ a b, row M (ans a) b = none)
    (f : ℤ → Bool) (W : ℕ → Bool) (d : ℕ) (hd : d ≤ r) (i : ℕ)
    (ha : ∀ j : ℕ, j < d → W (i+j) = (z f (2*r-d)).2.2 ((d:ℤ)-j)) :
    Reads M W i (z f (2*r-d)).1 d (ans (f (r:ℤ))) f := by
  induction d generalizing i with
  | zero =>
    rw [Nat.sub_zero,(h f).2.2]
    exact Reads.halt (hh _)
  | succ d ih =>
    obtain ⟨w,hw,he⟩ := return_row h hp f d hd
    have e := rest h hp f d (by omega) ((d:ℤ)+1) (by omega)
    rw [he] at e
    simp only [ite_true] at e
    have a := ha 0 (by omega)
    simp only [Nat.add_zero,Nat.cast_zero,sub_zero,Nat.cast_succ] at a
    rw [← a,e] at hw
    apply Reads.more hw
    apply ih (by omega)
    intro j hj
    rw [he]
    dsimp only
    rw [ite_eq_right (by omega : ¬ (d:ℤ) - j = (d:ℤ)+1),show i+1+j=i+(j+1) by omega,ha _ (by omega)]
    rw [show ((d+1:ℕ):ℤ)-((j+1:ℕ):ℤ) = (d:ℤ)-j by push_cast;ring]
theorem wrap (h : Runs r M q ans z) (hp : Path r z) (hh : ∀ a b, row M (ans a) b = none)
    (d : ℕ) (hd : d ≤ r) (f : ℤ → Bool) (u : Fin r → Bool) :
    ∃ (s : Fin k) (W : Fin r → Bool), Reads M (fun i => if h : i < r then W ⟨i,h⟩ else false)
      0 s d (ans (f (r:ℤ))) f ∧ ∀ i : Fin r, d ≤ i.val → W i = u i := by
  let W : Fin r → Bool := fun j => if j.val < d then (z f (2*r-d)).2.2 ((d:ℤ)-j.val) else u j
  refine ⟨(z f (2*r-d)).1,W,rtag h hp hh f _ d hd 0 ?_,?_⟩
  · intro j hj
    simp [W,hj,show j < r by omega]
  · intro j hj
    simp [W,show ¬j.val<d by omega]
end Full
end

section
namespace Full
variable {k r : ℕ} {M : Machine k} {ans : Bool → Fin k}

private def depth : Option (Fin r × Bool) → ℕ
  | none => r
  | some (i,_) => i.val

private def restore (a : Option (Fin r × Bool)) (u : Fin r → Bool) (j : ℤ) :=
  let b := if h : (j-1).toNat < r then u ⟨(j-1).toNat,h⟩ else false
  match a with
  | none => b
  | some (_,c) => if j = (r:ℤ) then c else b

private lemma get_bit (a : Option (Fin r × Bool)) (u : Fin r → Bool)
    (i : Fin r) (hi : i.val < depth a) : restore a u ((i.val:ℤ)+1) = u i := by
  rcases a with _|⟨j,c⟩
  · simp [restore,i.isLt]
  · simp only [depth] at hi
    have hn : (i.val:ℤ)+1 ≠ r := by omega
    simp [restore,i.isLt,hn]

private lemma no_go {s t : Fin k} {W : ℕ → Bool} {d : ℕ} {f : ℤ → Bool}
    (hg : ∀ b, ∃ w q, row M s b = some (w,true,q))
    (p : Reads M W 0 s d t f) : False := by
  obtain ⟨w,q,hw⟩ := hg (W 0)
  cases p with
  | halt h => rw [h] at hw; contradiction
  | more h _ => simp [h] at hw

theorem count (ha : Function.Injective ans)
    (hg : ∃ go : Fin r → Fin k, Function.Injective go ∧
      ∀ i b, ∃ w s, row M (go i) b = some (w,true,s))
    (h : ∀ (d : ℕ), d ≤ r → ∀ f : ℤ → Bool, ∀ u : Fin r → Bool,
      ∃ (s : Fin k) (W : Fin r → Bool),
      Reads M (fun i => if h : i < r then W ⟨i,h⟩ else false) 0 s d (ans (f (r:ℤ))) f ∧
      ∀ i : Fin r, d ≤ i.val → W i = u i) : 3*r + 1 ≤ k := by
  obtain ⟨go,gi,gg⟩ := hg
  have hd (a : Option (Fin r × Bool)) : depth a ≤ r := by
    rcases a with _|⟨j,c⟩
    · exact le_rfl
    · exact j.isLt.le
  choose S W hw using fun a u => h (depth a) (hd a) (restore a u) u
  have uniq (a b : Option (Fin r × Bool)) (u v : Fin r → Bool)
      (hs : S a u = S b v) (he : W a u = W b v) : a = b ∧ u = v := by
    have hp := (hw a u).1
    rw [hs,he] at hp
    obtain ⟨hd',ht,hf⟩ := reads_unique hp (hw b v).1
    have hb := ha ht
    have hab : a = b := by
      rcases a with _|⟨i,c⟩ <;> rcases b with _|⟨j,d⟩
      · rfl
      · simp only [depth] at hd'; omega
      · simp only [depth] at hd'; omega
      · simp [restore] at hb
        simp only [depth] at hd'
        rw [Fin.ext hd',hb]
    subst b
    refine ⟨rfl,?_⟩
    funext i
    by_cases hi : i.val < depth a
    · rw [← get_bit a u i hi,← get_bit a v i hi]
      exact hf i.val hi
    · rw [← (hw a u).2 i (by omega),← (hw a v).2 i (by omega),he]
  have sep (i : Fin r) (a : Option (Fin r × Bool)) (v : Fin r → Bool) : go i ≠ S a v := by
    intro he
    have hp := (hw a v).1
    rw [← he] at hp
    exact no_go (gg i) hp
  let G : (Fin r ⊕ Option (Fin r × Bool)) × (Fin r → Bool) → Fin k × (Fin r → Bool)
    | (.inl i,u) => (go i,u)
    | (.inr a,u) => (S a u,W a u)
  have hinj : Function.Injective G := by
    rintro ⟨i|a,u⟩ ⟨j|b,v⟩ he
    all_goals simp only [G,Prod.mk.injEq] at he
    · rw [gi he.1,he.2]
    · exact (sep i b v he.1).elim
    · exact (sep j a u he.1.symm).elim
    · obtain ⟨rfl,rfl⟩ := uniq a b u v he.1 he.2
      rfl
  have hc := Fintype.card_le_of_injective G hinj
  rw [Fintype.card_prod,Fintype.card_prod] at hc
  have hp : 0 < Fintype.card (Fin r → Bool) := Fintype.card_pos
  have hl := (Nat.mul_le_mul_right_iff hp).mp hc
  simp at hl
  omega
end Full
end

section
namespace Full

variable {r k : ℕ} {M : Machine k} {q : Fin k} {ans : Bool → Fin k}
  {z : (ℤ → Bool) → ℕ → State k}

namespace Forward

lemma readstep {c d : State k} (hs : stepAt M c = some d) :
    ∃ w b, row M c.1 (c.2.2 c.2.1) = some (w,b,d.1) ∧
      d.2.1 = c.2.1 + (if b then (1:ℤ) else -1) ∧ ∀ j, c.2.1 ≠ j → d.2.2 j = c.2.2 j := by
  unfold stepAt at hs
  dsimp only at hs
  unfold row
  cases hh : (if c.2.2 c.2.1 then (M c.1).2 else (M c.1).1) with
  | none => simp [hh] at hs
  | some v =>
    obtain ⟨w,b,s⟩ := v
    rw [hh,Option.map_some] at hs
    replace hs := Option.some.inj hs
    subst d
    exact ⟨w,b,rfl,rfl,fun j hj => ite_eq_right (Ne.symm hj)⟩

lemma unread (h : Runs r M q ans z) (hp : Path r z) (f : ℤ → Bool) (t : ℕ) (ht : t ≤ r) :
    ∀ i : ℤ, (t:ℤ) ≤ i → (z f t).2.2 i = f i := by
  induction t with
  | zero => intro i _; rw [(h f).2.1]
  | succ t ih =>
    intro i hi
    obtain ⟨_,_,_,_,hs⟩ := readstep ((h f).1.1 t (by omega))
    have hc : (z f t).2.1 = t := (hp f t (by omega)).trans (ite_eq_left (by omega))
    exact (hs i (by omega)).trans (ih (by omega) i (by omega))

lemma scan (hr : 1 ≤ r) (h : Runs r M q ans z) (hp : Path r z) (f : ℤ → Bool)
    (t : ℕ) (ht : t ≤ r) :
    ∃ w, row M (z f t).1 (f (t:ℤ)) = some (w,decide (t<r),(z f (t+1)).1) := by
  obtain ⟨w,b,hb,hd,_⟩ := readstep ((h f).1.1 t (by omega))
  rw [hp f t (by omega),ite_eq_left ht] at hb hd
  rw [unread h hp f t ht _ le_rfl] at hb
  rw [hp f (t+1) (by omega)] at hd
  have hb' : b = decide (t<r) := by
    cases b <;> by_cases h' : t<r <;> simp [h',show t+1 ≤ r ↔ t<r by omega] at hd ⊢
    omega
  exact ⟨w,by rwa [← hb']⟩

lemma same (hr : 1 ≤ r) (h : Runs r M q ans z) (hp : Path r z)
    (f g : ℤ → Bool) (t : ℕ) (ht : t ≤ r) (hfg : ∀ i : ℕ, i < t → f i = g i) :
    (z f t).1 = (z g t).1 := by
  induction t with
  | zero => rw [(h f).2.1,(h g).2.1]
  | succ t ih =>
    obtain ⟨u,hu⟩ := scan hr h hp f t (by omega)
    obtain ⟨v,hv⟩ := scan hr h hp g t (by omega)
    rw [ih (by omega) (fun i hi => hfg i (by omega)),hfg t (by omega),hv] at hu
    exact (congrArg (fun c : Move k => c.2.2) (Option.some.inj hu)).symm

end Forward

theorem forward (hr : 1 ≤ r) (ha : Function.Injective ans) (h : Runs r M q ans z) (hp : Path r z) :
    (∃ go : Fin r → Fin k, Function.Injective go ∧ ∀ i b, ∃ w s, row M (go i) b = some (w,true,s)) ∧
    (∀ a b, row M (ans a) b = none) := by
  let f : ℤ → Bool := fun _ => false
  have diff (i j : ℕ) (hij : i < j) (hj : j ≤ r) : (z f i).1 ≠ (z f j).1 := by
    intro he
    have shift (t : ℕ) (ht : j+t ≤ r) : (z f (i+t)).1 = (z f (j+t)).1 := by
      induction t with
      | zero => exact he
      | succ t ih =>
        obtain ⟨u,hu⟩ := Forward.scan hr h hp f (i+t) (by omega)
        obtain ⟨v,hv⟩ := Forward.scan hr h hp f (j+t) (by omega)
        change row M _ false = _ at hu hv
        rw [ih (by omega),hv] at hu
        exact (congrArg (fun c : Move k => c.2.2) (Option.some.inj hu)).symm
    have hh := shift (r-j) (by omega)
    rw [show j+(r-j) = r by omega] at hh
    obtain ⟨u,hu⟩ := Forward.scan hr h hp f (i+(r-j)) (by omega)
    obtain ⟨v,hv⟩ := Forward.scan hr h hp f r le_rfl
    change row M _ false = _ at hu hv
    rw [hh,hv] at hu
    simp [show i+(r-j) < r by omega] at hu
  constructor
  · refine ⟨fun i => (z f i.val).1,?_,?_⟩
    · intro i j he
      apply Fin.ext
      exact le_antisymm (le_of_not_gt fun hh => diff _ _ hh i.isLt.le he.symm)
        (le_of_not_gt fun hh => diff _ _ hh j.isLt.le he)
    · intro i b
      let g : ℤ → Bool := fun j => if j = (i.val : ℤ) then b else false
      have he := Forward.same hr h hp f g i.val i.isLt.le (by
        intro j hj
        simp [g,f,show (j:ℤ) ≠ i.val by omega])
      obtain ⟨w,hw⟩ := Forward.scan hr h hp g i.val i.isLt.le
      refine ⟨w,(z g (i.val+1)).1,?_⟩
      change row M (z f i.val).1 b = _
      rw [he]
      simpa only [g,ite_eq_left rfl,decide_eq_true i.isLt] using hw
  · intro a b
    let g : ℤ → Bool := fun j => if j = (r:ℤ) then a else b
    have hh := (h g).1.2
    rw [(h g).2.2] at hh
    have hg : g 0 = b := ite_eq_right (by omega)
    have hg' : g (r:ℤ) = a := ite_eq_left rfl
    simpa only [stepAt,hg,hg',Option.map_eq_none_iff,row] using hh

end Full
end

section
namespace Full
theorem lower {r k : ℕ} {ro : Bool} (hr : 1 ≤ r) (h : probe r k ro) : 3*r + 1 ≤ k := by
  obtain ⟨M,q,ans,ha,hh⟩ := h
  choose z hz using hh
  have H : Runs r M q ans z := fun f => ⟨(hz f).1,(hz f).2.1,(hz f).2.2.1⟩
  have hp : Path r z := path hr ha H
  obtain ⟨hg,he⟩ := forward hr ha H hp
  exact count ha hg (wrap H hp he)
end Full

theorem Conjectures.Goldbach.TmFullDataProbeOptimum : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let probe := fun (r k : ℕ) (ro : Bool) =>
      ∃ (M : Machine k) (q : Fin k) (ans : Bool → Fin k),
        Function.Injective ans ∧ ∀ f : ℤ → Bool,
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
          ∃ z : ℕ → State, valid z (2*r) ∧ z 0 = (q,0,f) ∧
            z (2*r) = (ans (f (r : ℤ)),0,f) ∧
            (ro = true → ∀ t, t ≤ 2*r → (z t).2.2 = f)
    ∀ r k : ℕ, 1 ≤ r → ∀ ro : Bool, (probe r k ro ↔ 3*r + 1 ≤ k)) := by
  intro _ _ _ _ _ r k hr ro
  exact Iff.intro (@Full.lower r k ro hr) (@Full.upper r k ro hr)
end
