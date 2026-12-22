import Mathlib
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

end WalkProbe

namespace WalkProbe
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

end WalkProbe

namespace WalkProbe

lemma bound {k n r s : ℕ} {M : Mach k} {z : ℕ → Z k} (h : Run M z n)
    (hs : step M (z n) = none)
    (b : ∀ i, (z 0).2.2 i = false) (c : ∀ i, (z n).2.2 i = false)
    (beg : (z 0).2.1 = 0) (ed : (z n).2.1 = 0)
    (hit : ∃ t ≤ n, (z t).2.1 = r) (hr : 1 ≤ r) (hn : n ≤ 2*r+2*s) :
    r+1 ≤ (s+1)*(k-1) := by
  classical
  obtain ⟨a,an,ha⟩ := hit
  have visits (x : Fin (r+1)) : ∃ t ≤ a, (x.val : ℤ) ≤ (z t).2.1 :=
    ⟨a,le_rfl, by omega⟩
  let τ := fun x => Nat.find (visits x)
  have le (x) : τ x ≤ a := (Nat.find_spec (visits x)).1
  have lt (x) : τ x < n := by have := le x; by_contra! e; rw [show a=n by omega,ed] at ha;omega
  have earlier (x) (t) (ht : t < τ x) : (z t).2.1 < (x.val : ℤ) := by
    have := le x
    exact lt_of_not_ge fun e => Nat.find_min (visits x) ht ⟨by omega,e⟩
  have atx (x) : (z (τ x)).2.1 = (x.val : ℤ) := by
    have e : (x.val : ℤ) ≤ (z (τ x)).2.1 := (Nat.find_spec (visits x)).2
    rcases Nat.eq_zero_or_pos (τ x) with f|f
    · rw [f,beg] at e ⊢;omega
    have := earlier x (τ x-1) (by omega)
    have p := slope h (Nat.sub_le (τ x) 1) (lt x).le
    omega
  have fr (x) : Fresh z (τ x) := fun t ht => (earlier x t ht).trans_eq (atx x).symm
  have delay (t) (ht : t ≤ n) : ∃ w : ℕ, (t:ℤ) = (z t).2.1 + 2*w := by
    induction t with
    | zero => exact ⟨0,by simp [beg]⟩
    | succ t ih =>
      obtain ⟨w,p⟩ := ih (by omega)
      obtain ⟨_,d,_,g,_⟩ := move (h t ht)
      split at g
      · exact ⟨w,by omega⟩
      · exact ⟨w+1,by omega⟩
  choose w hw using fun x => delay _ (lt x).le
  have ws (x) : w x ≤ s := by
    have l := slope h (le x) an
    have m := slope h an le_rfl
    have := hw x
    omega
  let U := (Finset.univ : Finset (Fin k)).erase (z n).1
  have mem (x) : (z (τ x)).1 ∈ U := by
    refine Finset.mem_erase.mpr ⟨fun e => ?_,Finset.mem_univ _⟩
    obtain ⟨_,_,st,_⟩ := move (h _ (lt x))
    rw [blank h b (lt x).le (fr x),e] at st
    simp [step,read,c,st] at hs
  let f : Fin (r+1) → Fin (s+1) × U := fun x => (⟨w x, Nat.lt_succ.mpr (ws x)⟩,⟨_,mem x⟩)
  have inj : Function.Injective f := by
    intro x y eq
    have u : w x = w y := congrArg (fun z => z.1.val) eq
    have v : (z (τ x)).1 = (z (τ y)).1 := congrArg (fun z => z.2.val) eq
    have d := hw x
    have g := hw y
    have l := atx x
    have m := atx y
    rcases lt_trichotomy (τ x) (τ y) with a|a|a
    · exact (noRep h b ed a (lt y).le (by omega) (fr x) (by omega) v).elim
    · rw [a] at l; exact Fin.ext (by omega)
    · exact (noRep h b ed a (lt x).le (by omega) (fr y) (by omega) v.symm).elim
  simpa [U,Finset.card_erase_of_mem] using Fintype.card_le_of_injective f inj

end WalkProbe
open WalkProbe


theorem Conjectures.Goldbach.TmProbeBackstepStateTradeoff : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    ∀ (k : ℕ) (M : Machine k),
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
      ∀ (r s : ℕ) (q : Fin k) (T : Bool → ℕ) (z : Bool → ℕ → State),
        let f := fun (b : Bool) (x : ℤ) => if x = (r : ℤ) then b else false
        1 ≤ r →
        (∀ b, z b 0 = (q,0,f b) ∧ valid (z b) (T b) ∧ (z b (T b)).2 = (0,f b)) →
        (z false (T false)).1 ≠ (z true (T true)).1 →
        T false ≤ 2*r + 2*s →
        r + 1 ≤ (s + 1) * (k - 1)) := by
  intro _ _ _ _ k M _ _ _ r s q T z f hr h ne hn
  have HA : ∀ b, Run M (z b) (T b) := fun b => (h b).2.1.1
  have HS : ∀ b, step M (z b (T b)) = none := fun b => (h b).2.1.2
  have H := hit (r := r) HA HS (by rw [(h false).1,(h true).1])
    (by rw [(h false).1,(h true).1]) (by intro i e;simp [(h false).1,(h true).1,f,e]) ne
  apply bound (HA false) (HS false) _ _ _ _ H hr hn
  all_goals simp [(h false).1,(h false).2.2,f]
