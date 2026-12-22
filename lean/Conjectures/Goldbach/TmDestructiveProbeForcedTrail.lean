import Mathlib

/- Count outward states and force the unique erasing return trail. -/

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
def wipe (r : ℕ) (f : ℤ → Bool) (i : ℤ) := if 0 ≤ i ∧ i < (r:ℤ) then false else f i
def Runs {k : ℕ} (r : ℕ) (M : Machine k) (q : Fin k) (ans : Bool → Fin k)
    (z : (ℤ → Bool) → ℕ → State k) :=
    ∀ f, valid M (z f) (2*r) ∧ z f 0 = (q,0,f) ∧ z f (2*r) = (ans (f (r:ℤ)),0,wipe r f)
def Path {k : ℕ} (r : ℕ) (z : (ℤ → Bool) → ℕ → State k) :=
    ∀ (f : ℤ → Bool) (t : ℕ), t ≤ 2*r → (z f t).2.1 = (if t ≤ r then (t:ℤ) else (2*r:ℤ)-t)
def solves (r k : ℕ) (M : Machine k) (q : Fin k) (ans : Bool → Fin k) :=
        Function.Injective ans ∧ ∀ f : ℤ → Bool,
          ∃ z : ℕ → State k, valid M z (2*r) ∧ z 0 = (q,0,f) ∧
            z (2*r) = (ans (f (r : ℤ)),0,wipe r f)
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
variable {r k : ℕ} {M : Machine k} {q : Fin k} {ans : Bool → Fin k} {z : (ℤ → Bool) → ℕ → State k}
theorem cardinal (ha : Function.Injective ans)
    (u : ∃ go : Fin (r+1) → Fin k, Function.Injective go ∧
      (∀ i, i.val < r → ∀ b, ∃ w s, row M (go i) b = some (w,true,s)) ∧
      (∀ b, ∃ w s, row M (go ⟨r,by omega⟩) b = some (w,false,s)) ∧
      (∀ a, row M (ans a) false = none)) :
    r+3 ≤ k ∧ (k = r+3 → ∀ s t, s ≠ t → ∀ b,
      (∃ w x, row M s b = some (w,false,x)) → (∃ w x, row M t b = some (w,false,x)) →
      b = true) := by
  obtain ⟨g,hg,hr,hl,hh⟩ := u
  have neq (i : Fin (r+1)) (a : Bool) : g i ≠ ans a := by
    intro e
    have v := hh a
    rw [← e] at v
    by_cases he : i.val < r
    · obtain ⟨_,_,h⟩ := hr i he false
      simp [v] at h
    · have ie : i = ⟨r,by omega⟩ := Fin.ext (by dsimp;omega)
      rw [ie] at v
      obtain ⟨_,_,h⟩ := hl false
      simp [v] at h
  let f : (Fin (r+1) ⊕ Bool) → Fin k := Sum.elim g ans
  have inj : Function.Injective f := by
    intro x y e
    cases x <;> cases y
    · exact congrArg Sum.inl (hg e)
    · exact (neq _ _ e).elim
    · exact (neq _ _ e.symm).elim
    · exact congrArg Sum.inr (ha e)
  have hs : r+3 ≤ k := by simpa using Fintype.card_le_of_injective f inj
  refine ⟨hs,?_⟩
  intro he s t hst b u v
  have onto := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [he]⟩
  cases b
  · have one (x : Fin k) (hx : ∃ w y, row M x false = some (w,false,y)) : x = g ⟨r,by omega⟩ := by
      obtain ⟨j,rfl⟩ := onto.2 x
      obtain ⟨w,y,hy⟩ := hx
      cases j with
      | inl i =>
        change row M (g i) false = _ at hy
        by_cases hv : i.val < r
        · obtain ⟨_,_,hc⟩ := hr i hv false
          simp [hc] at hy
        · exact congrArg g (show i = ⟨r,by omega⟩ from Fin.ext (by dsimp;omega))
      | inr a =>
        change row M (ans a) false = _ at hy
        simp [hh] at hy
    exact (hst ((one s u).trans (one t v).symm)).elim
  · rfl

theorem erase0 (hr : 1 ≤ r) (h : Runs r M q ans z) (hp : Path r z) (f : ℤ → Bool) :
    (z f r).2.2 0 = false := by
  have p (t : ℕ) (a : r ≤ t) (b : t ≤ 2*r) : (z f t).2.2 0 = (z f r).2.2 0 := by
    induction t, a using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      have he : (z f t).2.1 ≠ 0 := by rw [hp f t (by omega)];split <;> omega
      have hs := (h f).1.1 t (by omega)
      unfold stepAt at hs
      obtain ⟨⟨w,d,x⟩,_,e⟩ := Option.map_eq_some_iff.mp hs
      rw [← e]
      simp [Ne.symm he,ih (by omega)]
  have l := p (2*r) (by omega) le_rfl
  rw [(h f).2.2] at l
  simpa [wipe,show 0 < r by omega,show (0:ℤ)<r by omega] using l.symm

theorem uniq_trace (h : Runs r M q ans z) (f : ℤ → Bool) (v : ℕ → State k)
    (hv : valid M v (2*r)) (hv0 : v 0 = (q,0,f)) : v r = z f r := by
  suffices ∀ t ≤ 2*r, v t = z f t from this r (by omega)
  intro t ht
  induction t with
  | zero => exact hv0.trans (h f).2.1.symm
  | succ t ih =>
    have p := hv.1 t (by omega)
    rw [ih (by omega),(h f).1.1 t (by omega)] at p
    exact Option.some.inj p.symm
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

lemma both (hr : 1 ≤ r) (h : Runs r M q ans z) (hp : Path r z) (f : ℤ → Bool)
    (t : ℕ) (ht : t ≤ r) (b : Bool) :
    ∃ w s, row M (z f t).1 b = some (w,decide (t<r),s) := by
  let g : ℤ → Bool := fun j => if j = (t:ℤ) then b else f j
  have he := same hr h hp f g t ht (by
    intro j hj
    simp [g,show (j:ℤ) ≠ t by omega])
  obtain ⟨w,hw⟩ := scan hr h hp g t ht
  refine ⟨w,(z g (t+1)).1,?_⟩
  rw [he]
  simpa only [g,ite_eq_left rfl] using hw

end Forward

theorem outward (hr : 1 ≤ r) (_ha : Function.Injective ans)
    (h : Runs r M q ans z) (hp : Path r z) :
    ∃ go : Fin (r+1) → Fin k, Function.Injective go ∧
      (∀ i, i.val < r → ∀ b, ∃ w s, row M (go i) b = some (w,true,s)) ∧
      (∀ b, ∃ w s, row M (go ⟨r,by omega⟩) b = some (w,false,s)) ∧
      (∀ a, row M (ans a) false = none) := by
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
  refine ⟨fun i => (z f i.val).1,?_,?_,?_,?_⟩
  · intro i j he
    apply Fin.ext
    exact le_antisymm (le_of_not_gt fun hh => diff _ _ hh (Nat.le_of_lt_succ i.isLt) he.symm)
      (le_of_not_gt fun hh => diff _ _ hh (Nat.le_of_lt_succ j.isLt) he)
  · intro i hi b
    simpa only [decide_eq_true hi] using Forward.both hr h hp f i.val hi.le b
  · intro b
    simpa using Forward.both hr h hp f r le_rfl b
  · intro a
    let g : ℤ → Bool := fun _ => a
    have hh := (h g).1.2
    rw [(h g).2.2] at hh
    have hg : wipe r g 0 = false := ite_eq_left ⟨le_rfl,by omega⟩
    simpa only [stepAt,hg,g,Option.map_eq_none_iff,row] using hh

end Full
end

section
namespace Full

private def fw (f : ℤ → Bool) (t : ℕ) (i : ℤ) :=
  if 0 ≤ i ∧ i < t then decide (0 < i) else f i

private def bw (r : ℕ) (f : ℤ → Bool) (t : ℕ) (i : ℤ) :=
  if 0 ≤ i ∧ i < r then decide (0 < i ∧ i ≤ t) else f i

private lemma dp_step {k : ℕ} (M : Machine k) (s q : Fin k) (f g : ℤ → Bool) (x y : ℤ)
    (w d : Bool)
    (hs : (if f x then (M s).2 else (M s).1) = some (w,d,q))
    (hy : x + (if d then 1 else -1) = y)
    (hg : ∀ i : ℤ, (if i=x then w else f i) = g i) :
    stepAt M (s,x,f) = some (q,y,g) := by
  simp only [stepAt,hs,Option.map_some,hy,funext hg]

theorem upper {r k : ℕ} (hr : 1 ≤ r) (hk : r+3 ≤ k) : ∃ M q a, solves r k M q a := by
  classical
  let S := Fin (r+1) ⊕ Bool
  have hS : Fintype.card S ≤ Fintype.card (Fin k) := by
    simp only [S,Fintype.card_sum,Fintype.card_fin,Fintype.card_bool]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hS
  let ret := fun (b : Bool) => e (.inr b)
  let go := fun (t : ℕ) => e (.inl ⟨min t r,by omega⟩)
  let act : S → Bool → Option (Bool × Bool × Fin k) := fun u c => match u with
    | .inl t => if t.val < r then some (decide (0<t.val),true,go (t.val+1)) else some (c,false,ret c)
    | .inr b => if c then some (false,false,ret b) else none
  let rr := fun u => (act u false,act u true)
  let M : Machine k := Function.extend e rr (fun _ => (none,none))
  have atE (u : S) (c : Bool) : (if c then (M (e u)).2 else (M (e u)).1) = act u c := by
    rw [show M (e u) = rr u from e.injective.extend_apply _ _ _]
    cases c <;> rfl
  have atGo (t : ℕ) (ht : t < r) (c : Bool) :
      (if c then (M (go t)).2 else (M (go t)).1) = some (decide (0<t),true,go (t+1)) := by
    unfold go
    rw [atE]
    simp [act,min_eq_left ht.le,ht,go]
    rfl
  have atRet (b c : Bool) :
      (if c then (M (ret b)).2 else (M (ret b)).1) =
        if c then some (false,false,ret b) else none := by
    unfold ret
    rw [atE]
  have turn (c : Bool) : (if c then (M (go r)).2 else (M (go r)).1) =
        some (c,false,ret c) := by
    unfold go
    rw [atE]
    simp [act]
  refine ⟨M,go 0,ret,?_,?_⟩
  · exact fun _ _ h => Sum.inr.inj (e.injective h)
  intro f
  let b := f r
  let z : ℕ → State k := fun t => if t ≤ r then (go t,(t:ℤ),fw f t)
    else (ret b,((2*r-t:ℕ):ℤ),bw r f (2*r-t))
  have hw : bw r f 0 = wipe r f := by
    funext i
    simp only [bw,wipe,Nat.cast_zero]
    split <;> simp
  have last : z (2*r) = (ret b,0,wipe r f) := by simp [z,show ¬ 2*r ≤ r by omega,hw]
  refine ⟨z,⟨?_,?_⟩,?_,last⟩
  · intro t ht
    rcases lt_trichotomy t r with h|h|h
    · simp only [z,ite_eq_left h.le,ite_eq_left (show t+1 ≤ r by omega)]
      refine dp_step _ _ _ _ _ _ _ _ true (atGo t h _) (by simp) ?_
      intro i
      unfold fw
      split_ifs <;> simp_all only [decide_eq_decide] <;> grind
    · subst t
      simp only [z,ite_eq_left le_rfl,ite_eq_right (by omega : ¬ r+1 ≤ r),
        show 2*r-(r+1)=r-1 by omega]
      refine dp_step _ _ _ _ _ _ _ b false ?_ (by simp; omega) ?_
      · rw [turn]
        simp [fw,b]
      · intro i
        unfold fw bw b
        split_ifs <;> grind
    · simp only [z,ite_eq_right (by omega : ¬ t ≤ r),ite_eq_right (by omega : ¬ t+1 ≤ r)]
      refine dp_step _ _ _ _ _ _ _ false false ?_ (by simp; omega) ?_
      · rw [atRet]
        simp [bw,show 0 < 2*r-t by omega,show 2*r-t < r by omega]
      · intro i
        unfold bw
        split_ifs <;> grind
  · rw [last]
    simp only [stepAt,atRet, wipe, show (0:ℤ) < r by omega]
    simp
  · have he : fw f 0 = f := by
      funext i
      simp [fw]
    simp [z,he]
end Full
end

section
namespace Full
variable {r k : ℕ} {M : Machine k} {q : Fin k} {ans : Bool → Fin k}
  {z : (ℤ → Bool) → ℕ → State k}

private lemma back_step {c d : State k} (hs : stepAt M c = some d) :
    ∃ w b, row M c.1 (c.2.2 c.2.1) = some (w,b,d.1) ∧
      d.2.1 = c.2.1 + (if b then (1:ℤ) else -1) ∧
      ∀ j, d.2.2 j = if j = c.2.1 then w else c.2.2 j := by
  unfold stepAt at hs
  obtain ⟨⟨w,b,s⟩,he,rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨w,b,he,rfl,fun _ => rfl⟩

theorem back (_hr : 1 ≤ r) (ha : Function.Injective ans) (h : Runs r M q ans z)
    (hp : Path r z) (f : ℤ → Bool) (j : ℕ) (hj : 0 < j) (hu : j < r) :
    ∃ s t : Fin k, s ≠ t ∧ (∃ w x, row M s ((z f r).2.2 j) = some (w,false,x)) ∧
      ∃ w x, row M t ((z f r).2.2 j) = some (w,false,x) := by
  let g := fun i : ℤ => if i = (r:ℤ) then !(f i) else f i
  have fw (n : ℕ) (hn : n ≤ r) : (z f n).1 = (z g n).1 ∧
      ∀ i : ℤ, i < r → (z f n).2.2 i = (z g n).2.2 i := by
    induction n with
    | zero =>
      rw [(h f).2.1,(h g).2.1]
      exact ⟨rfl,fun i hi => by simp [g,hi.ne]⟩
    | succ n ih =>
      obtain ⟨hq,ht⟩ := ih (by omega)
      obtain ⟨w,b,he,_,hs⟩ := back_step ((h f).1.1 n (by omega))
      obtain ⟨v,c,hd,_,hh⟩ := back_step ((h g).1.1 n (by omega))
      have hpf : (z f n).2.1 = n := (hp f n (by omega)).trans (ite_eq_left (by omega))
      have hpg : (z g n).2.1 = n := (hp g n (by omega)).trans (ite_eq_left (by omega))
      rw [hpf,hq,ht _ (by omega)] at he
      rw [hpg,he] at hd
      obtain ⟨rfl,_,heq⟩ := Prod.mk.inj (Option.some.inj hd) |>.imp_right Prod.mk.inj
      refine ⟨heq,fun i hi => ?_⟩
      rw [hs,hh,hpf,hpg,ht i hi]
  have bw (a : ℤ → Bool) (n : ℕ) (hn : r ≤ n) (hn' : n ≤ 2*r) :
      ∀ i : ℤ, i ≤ (2*r:ℤ)-n → (z a n).2.2 i = (z a r).2.2 i := by
    induction n, hn using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n hn ih =>
      intro i hi
      obtain ⟨_,_,_,_,ht⟩ := back_step ((h a).1.1 n hn')
      rw [ht,hp a n (by omega),ite_eq_right (by split <;> omega)]
      exact ih (by omega) i (by omega)
  have left (a : ℤ → Bool) (n : ℕ) (hn : r < n) (hn' : n < 2*r) :
      ∃ w, row M (z a n).1 ((z a r).2.2 ((2*r:ℤ)-n)) = some (w,false,(z a (n+1)).1) := by
    obtain ⟨w,b,he,hd,_⟩ := back_step ((h a).1.1 n hn')
    rw [hp a n hn'.le,ite_eq_right (by omega)] at he hd
    rw [bw a n hn.le hn'.le _ le_rfl] at he
    rw [hp a (n+1) hn',ite_eq_right (by omega)] at hd
    have hb : b = false := by cases b <;> simp at hd ⊢; omega
    exact ⟨w,by rwa [← hb]⟩
  let m := 2*r-j
  have hm : r < m := by dsimp [m]; omega
  have hm' : m < 2*r := by dsimp [m]; omega
  refine ⟨(z f m).1,(z g m).1,?_,?_,?_⟩
  · intro he
    have same (n : ℕ) (hn : m ≤ n) (hn' : n ≤ 2*r) : (z f n).1 = (z g n).1 := by
      induction n, hn using Nat.le_induction with
      | base => exact he
      | succ n hn ih =>
        obtain ⟨w,hw⟩ := left f n (by omega) hn'
        obtain ⟨v,hv⟩ := left g n (by omega) hn'
        rw [ih (by omega),(fw r le_rfl).2 _ (by omega),hv] at hw
        exact (congrArg (fun c : Move k => c.2.2) (Option.some.inj hw)).symm
    have heq := same (2*r) hm'.le le_rfl
    rw [(h f).2.2,(h g).2.2] at heq
    have hfg : f r = g r := ha heq
    simp [g] at hfg
  · obtain ⟨w,hw⟩ := left f m hm hm'
    rw [show (2*r:ℤ)-m = j by dsimp [m]; omega] at hw
    exact ⟨w,_,hw⟩
  · obtain ⟨w,hw⟩ := left g m hm hm'
    rw [show (2*r:ℤ)-m = j by dsimp [m]; omega] at hw
    rw [(fw r le_rfl).2 j (by omega)]
    exact ⟨w,_,hw⟩

end Full
end

section
open Full

theorem Conjectures.Goldbach.TmDestructiveProbeForcedTrail : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let solves := fun (r k : ℕ) (M : Machine k) (q : Fin k) (a : Bool → Fin k) =>
      Function.Injective a ∧ ∀ f : ℤ → Bool,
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
        let g := fun i : ℤ => if 0 ≤ i ∧ i < (r : ℤ) then false else f i
        ∃ z : ℕ → State, valid z (2*r) ∧ z 0 = (q,0,f) ∧ z (2*r) = (a (f (r : ℤ)),0,g)
    ∀ r k : ℕ, 1 ≤ r →
      ((∃ M q a, solves r k M q a) ↔ r+3 ≤ k) ∧
      (∀ M q a, solves r (r+3) M q a →
        ∀ f : ℤ → Bool,
          let State := Fin (r+3) × ℤ × (ℤ → Bool)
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
          ∀ z : ℕ → State, valid z (2*r) → z 0 = (q,0,f) →
            ∀ j : ℕ, j < r → (z r).2.2 (j : ℤ) = decide (0 < j))) := by
  dsimp only
  intro r k hr
  refine ⟨⟨?_, fun hk => upper hr hk⟩, ?_⟩
  · rintro ⟨M,q,a,ha,h⟩
    choose z hz using h
    have H : Runs r M q a z := hz
    exact (cardinal ha (outward hr ha H (path hr ha H))).1
  · intro M q a s f v hv hv0 j hj
    change solves r (r+3) M q a at s
    obtain ⟨ha,h⟩ := s
    choose z hz using h
    have H : Runs r M q a z := hz
    have P : Path r z := path hr ha H
    rw [uniq_trace H f v hv hv0]
    by_cases j0 : j = 0
    · subst j
      simpa using erase0 hr H P f
    obtain ⟨s,t,n,u,w⟩ := back hr ha H P f j (by omega) hj
    simpa [show 0 < j by omega] using (cardinal ha (outward hr ha H P)).2 rfl s t n _ u w
end
