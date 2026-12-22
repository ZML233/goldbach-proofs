import Mathlib
import Conjectures.Goldbach.TmOrbitIntersection.Core
/- Project absolute trajectories to the relative state, where the published
Intersection rules classify nonterminating runs. Distances are recovered
separately from a cell which has to be overwritten. -/
namespace Excursions
open Intersection
variable {k : ℕ}

abbrev C (k : ℕ) := Fin k × (ℤ → Bool)
abbrev Z (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
abbrev Tab (k : ℕ) := Fin k → Bool → Option (Bool × Bool × Fin k)
def pair (e : Fin k) (p q : ℕ) : C k :=
    (e, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
        ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
def out (s : Fin k) (n : ℕ) : C k :=
    (s, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
lemma inject (e : Fin k) (p q a b : ℕ) (h : pair e p q = pair e a b) : p=a ∧ q=b := by
  have f (i : ℤ) := congrFun (congrArg Prod.snd h) i
  simp only [pair,decide_eq_decide] at f
  have h1 := f ((p:ℤ)+1)
  have h2 := f ((a:ℤ)+1)
  have h3 := f ((p:ℤ)+q+2)
  have h4 := f ((a:ℤ)+b+2)
  omega
lemma outinj (e : Fin k) : Function.Injective (out e) := by
  intro i j h
  have f (x : ℤ) := congrFun (congrArg Prod.snd h) x
  simp only [out,decide_eq_decide] at f
  have h1 := f i
  have h2 := f j
  omega


def P (e : Fin k) (p q : ℕ) (h : ℤ) : Z k :=
  (e,h,fun i : ℤ => decide ((h ≤ i ∧ i ≤ h+p) ∨ (h+p+2 ≤ i ∧ i ≤ h+p+q+2)))
def H (s : Fin k) (n : ℕ) (h : ℤ) : Z k :=
  (s,h,fun i : ℤ => decide (i = h-1 ∨ (h+1 ≤ i ∧ i ≤ h+n)))
def tick (tab : Tab k) (z : Z k) : Option (Z k) :=
  (tab z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ),
      fun i => if i = z.2.1 then b else z.2.2 i)
def rel (z : Z k) : C k := (z.1,fun i => z.2.2 (z.2.1+i))
def step (tab : Tab k) (x : C k) : Option (C k) :=
  (tab x.1 (x.2 0)).map fun (b,r,s) =>
    let d := if r then (1:ℤ) else -1
    (s,fun i => if d+i=0 then b else x.2 (d+i))
lemma proj (tab : Tab k) (x : Z k) : (tick tab x).map rel = step tab (rel x) := by
  simp only [tick,step,rel,add_zero,Option.map_map]
  cases tab x.1 (x.2.2 x.2.1) with
  | none => rfl
  | some r =>
    obtain ⟨b,r,s⟩ := r
    simp [rel,add_assoc]
lemma eqP {x : Z k} {e : Fin k} {p q : ℕ} :
    rel x = pair e p q ↔ x = P e p q x.2.1 := by
  rcases x with ⟨a,h,w⟩
  simp only [rel,pair,P,Prod.mk.injEq,true_and]
  refine and_congr_right fun _ => ?_
  constructor
  · intro z
    funext i
    have v := congrFun z (i-h)
    simp only [show h+(i-h)=i by omega] at v
    rw [v]
    simp only [decide_eq_decide]
    omega
  · intro z
    rw [z]
    funext i
    simp only [decide_eq_decide]
    omega
lemma pp (e : Fin k) (p q h) : rel (P e p q h) = pair e p q := eqP.mpr rfl
lemma hh (s : Fin k) (n h) : rel (H s n h) = out s n := by
  simp only [rel,H,out,Prod.mk.injEq,true_and]
  funext i
  simp only [decide_eq_decide]
  omega
lemma mirror (tab : Tab k) (x : Z k) (n) :
    (run (tick tab) x n).map rel = run (step tab) (rel x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((run (tick tab) x n).bind _).map rel = (run _ _ n).bind _
    rw [← ih]
    cases run (tick tab) x n with
    | none => rfl
    | some a => exact proj _ _
end Excursions

namespace Excursions
open Intersection
variable {k : ℕ}
variable {tab : Tab k} {e st : Fin k} {z : ℕ → Z k}
def go (tab : Tab k) (x : Z k) (y : ℤ → Z k) :=
  ∃ t h, 0<t ∧ run (tick tab) x t = some (y h)
lemma rules (hn : ∀ (p q : ℕ) (h : ℤ), 2 ≤ p → 2 ≤ q →
      (p.Prime ∧ q.Prime → go tab (P e p q h) (P e (p+q) 2)) ∧
      (¬ (p.Prime ∧ q.Prime) → go tab (P e p q h) (P e (p-1) (q+1))))
    (ho : ∀ (q : ℕ) (h : ℤ), 2 ≤ q → go tab (P e 1 q h) (H st (q+1)))
    (ht : ∀ (n : ℕ) (h : ℤ), tick tab (H st n h) = none) :
    Rules (step tab) (pair e) (out st) := by
  refine ⟨fun p q a b _ _ _ _ => inject e p q a b,outinj st,?_,?_,?_⟩
  · intro n
    have h := proj tab (H st n 0)
    rw [ht,hh] at h
    exact h.symm
  · intro q hq
    obtain ⟨u,h,_,r⟩ := ho q 0 hq
    have h := mirror tab (P e 1 q 0) u
    rw [r,pp,Option.map_some,hh] at h
    exact ⟨u,h.symm⟩
  · intro p q hp hq
    have f (a b) (g : go tab (P e p q 0) (P e a b)) :
        reaches (step tab) (pair e p q) (pair e a b) := by
      obtain ⟨u,h,_,r⟩ := g
      have h := mirror tab (P e p q 0) u
      rw [r,pp,Option.map_some,pp] at h
      exact ⟨u,h.symm⟩
    exact ⟨fun h => f _ _ ((hn _ _ 0 hp hq).1 h),fun h => f _ _ ((hn _ _ 0 hp hq).2 h)⟩
variable (R : Rules (step tab) (pair e) (out st)) (w : ∀ t, tick tab (z t) = some (z (t+1)))
def At (z : ℕ → Z k) (e : Fin k) (s p q : ℕ) := rel (z s) = pair e p q
include w
lemma along (s n : ℕ) : run (step tab) (rel (z s)) n = some (rel (z (s+n))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run _ _ n).bind _ = _
    rw [ih,Option.bind_some,← proj,w]
    rfl
include R
lemma forever {s p q} (hp : 1≤p) (hq : 2≤q) (a : At z e s p q) :
    (p+q) % 2 = 0 ∧ ∀ X : ℕ, p+q ≤ X → X % 2 = 0 → ∃ t>s, At z e t X 2 := by
  have nob : ¬ ∃ i, block p q i := by
    intro bad
    obtain ⟨i,n,h⟩ := (stopInfo R p q hp hq).2.1 bad
    have u := along w s (n+1)
    unfold At at a
    rw [a] at u
    have := terminal h (R.stop i) u
    omega
  have ev : (p+q) % 2 = 0 := by
    by_contra h
    exact nob (oddBad p q (by omega))
  refine ⟨ev,?_⟩
  intro X l ex
  have r := arrive R p q X hp hq l (by omega) (fun i _ b => nob ⟨i,b⟩)
  rw [dest,ite_eq_right (fun h => nob ⟨X,h⟩)] at r
  obtain ⟨n,h⟩ := r
  have u := along w s n
  unfold At at a
  rw [a,h] at u
  have atx := (Option.some.inj u).symm
  refine ⟨s+n,?_,atx⟩
  by_contra r
  have v : s+n=s := by omega
  rw [v,a] at atx
  have := inject _ _ _ _ _ atx
  omega
lemma order {s p q} (hp : 1≤p) (hq : 2≤q) (a : At z e s p q)
    (X) (l : p+q ≤ X) (ev : X % 2 = 0) :
    ∃ t>s, At z e t X 2 ∧ ∀ v i j, t ≤ v → 1 ≤ i → 2 ≤ j → At z e v i j → X+2 ≤ i+j := by
  obtain ⟨t,g,h⟩ := (forever R w hp hq a).2 X l ev
  refine ⟨t,g,h,?_⟩
  intro v i j hv hi hj m
  by_contra d
  obtain ⟨ep,arr⟩ := forever R w hi hj m
  obtain ⟨b,y,c⟩ := arr X (by omega) ev
  have t1 := along w s (t-s)
  have b1 := along w s (b-s)
  unfold At at a h c
  rw [a,show s+(t-s)=t by omega,h] at t1
  rw [a,show s+(b-s)=b by omega,c] at b1
  have := (stopInfo R p q hp hq).1 t1 b1
  omega
end Excursions

namespace Excursions
open Intersection
variable {k : ℕ}
variable {tab : Tab k} {e : Fin k} {z : ℕ → Z k}
variable (w : ∀ t, tick tab (z t) = some (z (t+1)))
include w
lemma speed {i j : ℕ} (hi : i ≤ j) :
    (z j).2.1 - (z i).2.1 ≤ (j:ℤ)-i ∧ (z i).2.1 - (z j).2.1 ≤ (j:ℤ)-i := by
  induction j,hi using Nat.le_induction with
  | base => omega
  | succ j hj ih =>
    have h := w j
    unfold tick at h
    obtain ⟨⟨b,r,s⟩,_,v⟩ := Option.map_eq_some_iff.mp h
    have e := congrArg (fun x : Z k => x.2.1) v
    dsimp at e
    split at e <;> omega
lemma visit {u v : ℕ} (l : u ≤ v) (r : ℤ) (d : (z u).2.2 r ≠ (z v).2.2 r) :
    ∃ t : ℕ, u ≤ t ∧ t < v ∧ (z t).2.1 = r := by
  induction v,l using Nat.le_induction with
  | base => exact (d rfl).elim
  | succ v h ih =>
    by_cases b : (z v).2.1=r
    · exact ⟨v,h,by omega,b⟩
    have p := w v
    unfold tick at p
    obtain ⟨⟨j,k,m⟩,_,a⟩ := Option.map_eq_some_iff.mp p
    have cons : (z (v+1)).2.2 r = (z v).2.2 r := by
      rw [← a]
      simp [Ne.symm b]
    rw [cons] at d
    obtain ⟨t,f,g,e⟩ := ih d
    exact ⟨t,f,by omega,e⟩
lemma travel {u v X j : ℕ} (l : u ≤ v) (m : j+2 ≤ X)
    (h : At z e u (X-j) (j+2)) (g : At z e v (X-(j+1)) (j+1+2)) :
    let a := (z u).2.1
    let b := (z v).2.1
    let r := max a b + (if a=b then ((X-j:ℕ):ℤ)+1 else (X:ℤ)+4)
    (∃ t : ℕ, u < t ∧ t < v ∧ (z t).2.1 = r) ∧
          ((u : ℤ)+(r-a)+(r-b) ≤ (v : ℤ)) := by
  intro a b r
  have eq : (z u).2.2 r ≠ (z v).2.2 r := by
    have q := congrArg (fun w : Z k => w.2.2 r) (eqP.mp h)
    have p := congrArg (fun w : Z k => w.2.2 r) (eqP.mp g)
    dsimp only [P] at q p
    rw [q,p]
    simp only [ne_eq,decide_eq_decide]
    dsimp only [r,a,b]
    split <;> omega
  obtain ⟨t,f,d,p⟩ := visit w l r eq
  have ra : a < r := by dsimp only [r]; split <;> omega
  have hh : u<t := by
    rcases f.eq_or_lt with z|z
    · subst t; exact (ra.ne p).elim
    exact z
  refine ⟨⟨t,hh,d,p⟩,?_⟩
  have x := speed w f
  have y := speed w d.le
  dsimp only [a,b]
  omega
end Excursions

namespace Excursions
open Intersection
variable {k : ℕ}
variable {tab : Tab k} {e st : Fin k} {z : ℕ → Z k}
variable (R : Rules (step tab) (pair e) (out st)) (w : ∀ t, tick tab (z t) = some (z (t+1)))
include R w
lemma far {s p q} (hp : 1≤p) (hq : 2≤q) (a : At z e s p q) (B : ℕ) :
    ∃ t i j, B+s ≤ t ∧ 1 ≤ i ∧ 2 ≤ j ∧ At z e t i j := by
  induction B with
  | zero => exact ⟨s,p,q,by omega,hp,hq,a⟩
  | succ B ih =>
    obtain ⟨t,i,j,l,f,g,h⟩ := ih
    have u := forever R w f g h
    obtain ⟨v,d,hv⟩ := u.2 (i+j) le_rfl u.1
    exact ⟨v,i+j,2,by omega,by omega,le_rfl,hv⟩
lemma chain {s p q} (hp : 1≤p) (hq : 2≤q) (a : At z e s p q) (B L : ℕ) :
    ∃ (X : ℕ) (T : ℕ → ℕ), B+L+2 ≤ X ∧ X % 2=0 ∧ B+s ≤ T 0 ∧
      (∀ j, j ≤ L → At z e (T j) (X-j) (j+2)) ∧
      ∀ j, j<L → ¬ (X-j).Prime ∧ T j ≤ T (j+1) := by
  obtain ⟨u,i,l,h,f,g,v⟩ := far R w hp hq a B
  let N := B+2*L+i+l+4
  let X := 2*N.factorial+2*L+2
  have sn := Nat.self_le_factorial N
  have n : B+2*L+i+l+4 ≤ N := le_rfl
  have lb : B+L+2 ≤ X := by unfold X;omega
  have ev : X % 2 = 0 := by unfold X;omega
  have bad (j) (hj : j<L) : ¬ (X-j).Prime := by
    let d := 2*L+2-j
    have u : d ∣ N.factorial := Nat.dvd_factorial (by unfold d;omega) (by unfold d;omega)
    have dv : d ∣ X-j := by
      rw [show X-j=2*N.factorial+d by unfold X d;omega]
      exact dvd_add (dvd_mul_of_dvd_right u 2) (dvd_refl _)
    intro p
    have := p.eq_one_or_self_of_dvd _ dv
    unfold d X at this
    omega
  obtain ⟨t,lt,y⟩ := (forever R w f g v).2 X (by unfold X;omega) ev
  have stepper (j r : ℕ) : ∃ v ≥ r, j<L → At z e r (X-j) (j+2) →
      At z e v (X-(j+1)) (j+1+2) := by
    by_cases m : j<L ∧ At z e r (X-j) (j+2)
    · obtain ⟨n,x⟩ := (R.next (X-j) (j+2) (by omega) (by omega)).2 (fun h => bad j m.1 h.1)
      have z' := along w r n
      rw [show rel (z r) = _ from m.2,x] at z'
      refine ⟨r+n,by omega,fun _ _ => ?_⟩
      rw [show X-(j+1)=X-j-1 by omega,show j+1+2=j+2+1 by omega]
      exact (Option.some.inj z').symm
    exact ⟨r,le_rfl,fun a b => (m ⟨a,b⟩).elim⟩
  choose nextT hi good using stepper
  let T := fun j => Nat.rec (motive:=fun _ => ℕ) t nextT j
  refine ⟨X,T,lb,ev,show B+s ≤ t by omega,?_,fun j hj => ⟨bad j hj,hi j (T j)⟩⟩
  intro j hj
  induction j with
  | zero => exact y
  | succ j ih => exact good j (T j) hj (ih (by omega))
end Excursions

open Excursions
theorem Conjectures.Goldbach.TmForcedExcursions : (by
  classical
  exact
    ∀ (k : ℕ) (tab : Fin k → Bool → Option (Bool × Bool × Fin k)),
    let Z := Fin k × ℤ × (ℤ → Bool)
    let tick := fun z : Z =>
      (tab z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ),
          fun i => if i = z.2.1 then b else z.2.2 i)
    let peaks := fun z : ℕ → Z =>
      ∀ B : ℕ, ∃ i j l : ℕ, B ≤ i ∧ i < j ∧ j < l ∧
        max (z i).2.1 (z l).2.1 + (B : ℤ) < (z j).2.1
    ∀ entry stop : Fin k,
    let P := fun (p q : ℕ) (h : ℤ) =>
      (entry,h,fun i : ℤ => decide ((h ≤ i ∧ i ≤ h+p) ∨
        (h+p+2 ≤ i ∧ i ≤ h+p+q+2)))
    let H := fun (n : ℕ) (h : ℤ) =>
      (stop,h,fun i : ℤ => decide (i = h-1 ∨ (h+1 ≤ i ∧ i ≤ h+n)))
    let go := fun (x : Z) (y : ℤ → Z) => ∃ (t : ℕ) (h : ℤ), 0 < t ∧
      Nat.rec (motive := fun _ => Option Z) (some x) (fun _ u => u.bind tick) t = some (y h)
    (∀ (p q : ℕ) (h : ℤ), 2 ≤ p → 2 ≤ q →
      (p.Prime ∧ q.Prime → go (P p q h) (P (p+q) 2)) ∧
      (¬ (p.Prime ∧ q.Prime) → go (P p q h) (P (p-1) (q+1)))) →
    (∀ (q : ℕ) (h : ℤ), 2 ≤ q → go (P 1 q h) (H (q+1))) →
    (∀ (n : ℕ) (h : ℤ), tick (H n h) = none) →
    ∀ (z : ℕ → Z), (∀ t, tick (z t) = some (z (t+1))) →
      ∀ (s p q : ℕ) (h : ℤ), 1 ≤ p → 2 ≤ q → z s = P p q h →
      (p+q) % 2 = 0 ∧ peaks z ∧
      (∀ X : ℕ, p+q ≤ X → X % 2 = 0 →
        ∃ t : ℕ, s < t ∧ z t = P X 2 (z t).2.1 ∧
          ∀ (v a b : ℕ), t ≤ v → 1 ≤ a → 2 ≤ b →
            z v = P a b (z v).2.1 → X+2 ≤ a+b) ∧
      ∀ B L : ℕ, ∃ (X : ℕ) (T : ℕ → ℕ), B+L+2 ≤ X ∧ X % 2 = 0 ∧ B+s ≤ T 0 ∧
        (∀ j : ℕ, j ≤ L → z (T j) = P (X-j) (j+2) (z (T j)).2.1) ∧
        ∀ j : ℕ, j < L → ¬ (X-j).Prime ∧
          let u := T j
          let v := T (j+1)
          let a := (z u).2.1
          let b := (z v).2.1
          let r := max a b + (if a = b then ((X-j : ℕ) : ℤ)+1 else (X : ℤ)+4)
          (∃ t : ℕ, u < t ∧ t < v ∧ (z t).2.1 = r) ∧
          ((u : ℤ)+(r-a)+(r-b) ≤ (v : ℤ))) := by
  intro k tab Z tick peaks en st P H go hn ho ht z w s p q h hp hq y
  have R := rules (tab:=tab) (e:=en) (st:=st) hn ho ht
  have a : At z en s p q := by
    unfold At
    rw [y]
    exact pp _ _ _ _
  refine ⟨(forever R w hp hq a).1,?_,?_,?_⟩
  · intro B
    obtain ⟨X,T,l,_,u,g,d⟩ := chain R w hp hq a B 1
    have m := (travel w (d 0 (by decide)).2 (by omega) (g 0 (by decide)) (g 1 le_rfl)).1
    obtain ⟨t,r,v,e⟩ := m
    refine ⟨T 0,t,T 1,by omega,r,v,?_⟩
    simp only [zero_add,Nat.sub_zero] at e
    rw [e]
    split <;> omega
  · intro X l ev
    obtain ⟨t,f,g,d⟩ := order R w hp hq a X l ev
    exact ⟨t,f,eqP.mp g,fun v i j r m n eq => d v i j r m n (eqP.mpr eq)⟩
  · intro B L
    obtain ⟨X,T,l,f,u,g,d⟩ := chain R w hp hq a B L
    refine ⟨X,T,l,f,u,fun j m => eqP.mp (g j m),?_⟩
    intro j hj
    exact ⟨(d j hj).1,travel w (d j hj).2 (by omega) (g j hj.le) (g (j+1) hj)⟩
