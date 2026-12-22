import Mathlib.Algebra.BigOperators.Intervals

namespace PaddedTrace

private abbrev Q := Fin 18
private abbrev Tape := ℤ → Bool
private abbrev Table := Q → Bool → Option (Bool × Bool × Q)
private abbrev Cfg := Q × ℤ × Tape

private def step (T : Table) (z : Cfg) : Option Cfg :=
  (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
    (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)

private def Go (T : Table) (l u : ℤ) (c d : Cfg) (k : ℕ) : Prop :=
  ∃ v : ℕ → Cfg, v 0 = c ∧ v k = d ∧ ∀ j : ℕ, j < k →
    let z := v j
    step T z = some (v (j+1)) ∧ l ≤ z.2.1 ∧ z.2.1 ≤ u ∧
      z.1 ≠ 3 ∧ (true = true → z.1 ≠ 10)

variable {T : Table} {l u : ℤ} {c d e : Cfg} {k a z : ℕ}

private theorem Go.join (h : Go T l u c d k) (g : Go T l u d e a) (hz : k+a = z) :
    Go T l u c e z := by
  subst z
  obtain ⟨v, hv, hd, hvj⟩ := h
  obtain ⟨w, hw, he, hwj⟩ := g
  let r := fun j => if j < k then v j else w (j-k)
  have left (j : ℕ) (hj : j ≤ k) : r j = v j := by
    rcases hj.eq_or_lt with h|h
    · subst j
      simp [r, hw, hd]
    · exact ite_eq_left h
  have right (j : ℕ) (hj : k ≤ j) : r j = w (j-k) := ite_eq_right (by omega)
  refine ⟨r, (left 0 (by omega)).trans hv, ?_, ?_⟩
  · rw [right _ (by omega), Nat.add_sub_cancel_left, he]
  · intro j hj
    dsimp only
    by_cases h : j < k
    · rw [left j (by omega), left (j+1) (by omega)]
      exact hvj j h
    · rw [right j (by omega), right (j+1) (by omega), show j+1-k = j-k+1 by omega]
      exact hwj _ (by omega)

private theorem Go.one {p y : ℤ} {s q : Q} {b w r : Bool} {f g : Tape}
    (rule : T s b = some (w,r,q)) (hs : s ≠ 3) (ht : s ≠ 10)
    (hp : l ≤ p) (hu : p ≤ u) (hy : y = p + (if r then 1 else -1))
    (read : f p = b) (write : g p = w) (rest : ∀ i, i ≠ p → f i = g i) :
    Go T l u (s,p,f) (q,y,g) 1 := by
  refine ⟨fun j => if j = 0 then (s,p,f) else (q,y,g), rfl, rfl, ?_⟩
  intro j hj
  have : j = 0 := by omega
  subst j
  refine ⟨?_, hp, hu, hs, fun _ => ht⟩
  have eq : (fun i => if i = p then w else f i) = g := by
    funext i
    by_cases h : i = p
    · subst i
      exact (ite_eq_left rfl).trans write.symm
    · exact (ite_eq_right h).trans (rest i h)
  change step T (s,p,f) = some (q,y,g)
  simp only [step, read, rule, Option.map_some, eq, hy]

private def strip (r : Bool) (p x i : ℤ) : Prop :=
  if r then p ≤ i ∧ i < x else x < i ∧ i ≤ p

-- A constant scan followed by the transition at its stopping cell.
private theorem Go.scan {p x y : ℤ} {s q : Q} {b w r b' w' r' : Bool} {f g : Tape}
    (loop : T s b = some (w,r,s)) (stop : T s b' = some (w',r',q))
    (hs : s ≠ 3) (ht : s ≠ 10)
    (hp : l ≤ p) (hu : p ≤ u) (hl : l ≤ x) (hx : x ≤ u)
    (len : x = p + (if r then (k : ℤ) else -(k : ℤ)))
    (hy : y = x + (if r' then 1 else -1))
    (read : f x = b') (write : g x = w')
    (mid : ∀ i, strip r p x i → f i = b ∧ g i = w)
    (rest : ∀ i, i ≠ x → ¬strip r p x i → f i = g i) :
    Go T l u (s,p,f) (q,y,g) (k+1) := by
  induction k generalizing p f with
  | zero =>
    simp at len
    subst p
    exact Go.one stop hs ht hl hx hy read write (fun i h =>
      rest i h (by cases r <;> simp [strip]))
  | succ k ih =>
    let p' := p + (if r then 1 else -1 : ℤ)
    let f' := fun i => if i = p then w else f i
    have first : strip r p x p := by cases r <;> simp [strip] at len ⊢ <;> omega
    have ne : x ≠ p := by cases r <;> simp [strip] at first <;> omega
    have h1 : Go T l u (s,p,f) (s,p',f') 1 :=
      Go.one loop hs ht hp hu rfl (mid p first).1 (ite_eq_left rfl)
        (fun i hi => (ite_eq_right hi).symm)
    refine h1.join (ih (p := p') (f := f') ?_ ?_ ?_ ?_ ?_ ?_) (by omega)
    · cases r <;> simp [p'] at len ⊢ <;> omega
    · cases r <;> simp [p'] at len ⊢ <;> omega
    · cases r <;> simp [p'] at len ⊢ <;> omega
    · exact (ite_eq_right ne).trans read
    · intro i hi
      have h : i ≠ p ∧ strip r p x i := by
        cases r <;> simp [strip,p'] at hi ⊢ <;> omega
      exact ⟨(ite_eq_right h.1).trans (mid i h.2).1, (mid i h.2).2⟩
    · intro i hix hi
      by_cases he : i = p
      · subst i
        exact (ite_eq_left rfl).trans (mid p first).2.symm
      · exact (ite_eq_right he).trans (rest i hix (by
          cases r <;> simp [strip,p'] at hi ⊢ <;> omega))

-- The window ends at u. The progress hole is x and the residue hole is h.
private def entry (b u : ℤ) (f : Tape) (w : Bool) (m x h i : ℤ) : Bool :=
  if b-1 ≤ i ∧ i ≤ u then
    decide (i ≠ x ∧ i ≠ h ∧ (if w then i ≠ m else i ≤ m ∨ h < i))
  else f i

private def holes (b u : ℤ) (f : Tape) (x h i : ℤ) : Bool :=
  if b-1 ≤ i ∧ i ≤ u then decide (i ≠ x ∧ i ≠ h) else f i

private def cleared (b u : ℤ) (f : Tape) (m x h i : ℤ) : Bool :=
  if b-1 ≤ i ∧ i ≤ u then decide ((i < x ∨ m ≤ i) ∧ i ≠ h) else f i

private def marked (b u : ℤ) (f : Tape) (w : Bool) (m x h i : ℤ) : Bool :=
  if b-1 ≤ i ∧ i ≤ u then decide (i ≠ x ∧ i ≠ h ∧ (if w then i ≠ m else True)) else f i

private def filled (b u : ℤ) (f : Tape) (w : Bool) (m x h i : ℤ) : Bool :=
  if b-1 ≤ i ∧ i ≤ u then
    decide (i ≠ x ∧ (if w then i ≠ m else i ≤ m ∨ h < i))
  else f i

variable {b m x h : ℤ} {f : Tape} {w : Bool} {t r j : ℕ}

private theorem restore
    (h6 : T 6 w = some (true,false,6)) (h67 : T 6 (!w) = some (true,false,7))
    (h7 : T 7 true = some (false,false,7)) (h78 : T 7 false = some (false,false,8))
    (bx : b-1 ≤ x) (xm : x = m-t-1) (mh : h = m+1+r) (hu : h ≤ u) :
    Go T (b-2) (u+1) (6,m+r,entry b u f w m x h)
      (8,x-1,cleared b u f m x h) (r+t+2) := by
  have a6 : Go T (b-2) (u+1) (6,m+r,entry b u f w m x h)
      (7,m-1,holes b u f x h) (r+1) := by
    refine Go.scan (x := m) h6 h67 (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by simp) (by simp [sub_eq_add_neg]) ?_ ?_ ?_ ?_
    all_goals
      intros
      cases w <;> simp only [entry, holes, strip, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at * <;>
        split <;> first | rfl | omega |
          (simp only [decide_eq_true_iff, decide_eq_false_iff_not, decide_eq_decide]; omega)
  have a7 : Go T (b-2) (u+1) (7,m-1,holes b u f x h)
      (8,x-1,cleared b u f m x h) (t+1) := by
    refine Go.scan (x := x) h7 h78 (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by simp; omega) (by simp [sub_eq_add_neg]) ?_ ?_ ?_ ?_
    all_goals
      intros
      simp only [holes, cleared, strip, Bool.false_eq_true, ↓reduceIte] at *
      split <;> first | rfl | omega |
          (simp only [decide_eq_true_iff, decide_eq_false_iff_not, decide_eq_decide]; omega)
  exact a6.join a7 (by omega)

private theorem finish
    (h80 : T 8 false = some (false,true,0))
    (h0 : T 0 false = some (true,true,0)) (h010 : T 0 true = some (false,true,10))
    (fl : f (b-2) = false) (xb : x = b-1) (xm : x = m-t-1) (mh : m < h) (hu : h ≤ u) :
    Go T (b-2) (u+1) (8,x-1,cleared b u f m x h)
      (10,m+1,holes b u f m h) (t+3) := by
  have a8 : Go T (b-2) (u+1) (8,x-1,cleared b u f m x h)
      (0,x,cleared b u f m x h) 1 := by
    have he : cleared b u f m x h (x-1) = false := by
      unfold cleared
      rw [ite_eq_right (by omega), show x-1 = b-2 by omega, fl]
    exact Go.one h80 (by decide) (by decide) (by omega) (by omega)
      (by simp) he he (fun _ _ => rfl)
  have a0 : Go T (b-2) (u+1) (0,x,cleared b u f m x h)
      (10,m+1,holes b u f m h) (t+1+1) := by
    refine Go.scan (x := m) h0 h010 (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by simp; omega) rfl ?_ ?_ ?_ ?_
    all_goals
      intros
      simp only [cleared, holes, strip, ↓reduceIte] at *
      split <;> first | rfl | omega |
        (simp only [decide_eq_true_iff, decide_eq_false_iff_not, decide_eq_decide]; omega)
  exact a8.join a0 (by omega)

set_option maxHeartbeats 2000000 in
private theorem advance
    (h811 : T 8 true = some (false,true,11))
    (h11 : T 11 false = some (true,true,11)) (h115 : T 11 true = some (!w,true,5))
    (h5 : T 5 true = some (w,true,5)) (h512 : T 5 false = some (w,true,12))
    (bx : b ≤ x) (xm : x = m-t-1) (mh : h = m+1+r) (hu : h ≤ u) :
    Go T (b-2) (u+1) (8,x-1,cleared b u f m x h)
      (12,h+1,filled b u f w m (x-1) h) (t+r+4) := by
  have a8 : Go T (b-2) (u+1) (8,x-1,cleared b u f m x h)
      (11,x,cleared b u f m (x-1) h) 1 := by
    refine Go.one h811 (by decide) (by decide) (by omega) (by omega)
      (by simp) ?_ ?_ ?_
    all_goals
      intros
      unfold cleared
      split <;> first | rfl | omega |
        (simp only [decide_eq_true_iff, decide_eq_false_iff_not, decide_eq_decide]; omega)
  have a11 : Go T (b-2) (u+1) (11,x,cleared b u f m (x-1) h)
      (5,m+1,marked b u f w m (x-1) h) (t+1+1) := by
    refine Go.scan (x := m) h11 h115 (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by simp; omega) rfl ?_ ?_ ?_ ?_
    all_goals
      intros
      cases w <;> simp only [cleared, marked, strip, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] at * <;>
        split <;> first | rfl | omega |
          (simp only [decide_eq_true_iff, decide_eq_false_iff_not, decide_eq_decide, and_true]; omega)
  have a5 : Go T (b-2) (u+1) (5,m+1,marked b u f w m (x-1) h)
      (12,h+1,filled b u f w m (x-1) h) (r+1) := by
    refine Go.scan (x := h) h5 h512 (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) mh rfl ?_ ?_ ?_ ?_
    all_goals
      intros
      cases w <;> simp only [marked, filled, strip, Bool.false_eq_true, ↓reduceIte] at * <;>
        split <;> first | rfl | omega |
          (simp only [decide_eq_true_iff, decide_eq_false_iff_not, decide_eq_decide, and_true]; omega)
  exact (a8.join a11 rfl).join a5 (by omega)

private theorem release
    (h126 : T 12 true = some (false,false,6)) (bx : b-1 ≤ x)
    (xm : x < m) (mh : m ≤ h) (hu : h < u) :
    Go T (b-2) (u+1) (12,h+1,filled b u f w m x h)
      (6,h,entry b u f w m x (h+1)) 1 := by
  refine Go.one h126 (by decide) (by decide) (by omega) (by omega)
    (by simp) ?_ ?_ ?_
  all_goals
    intros
    cases w <;> simp only [filled, entry, Bool.false_eq_true, ↓reduceIte] <;>
      split <;> first | rfl | omega |
        (simp only [decide_eq_true_iff, decide_eq_false_iff_not, decide_eq_decide]; omega)

private theorem wrap
    (h126 : T 12 true = some (false,false,6)) (h121 : T 12 false = some (false,false,1))
    (h1 : T 1 w = some (true,false,1)) (h112 : T 1 (!w) = some (!w,true,12))
    (fu : f (u+1) = false) (bx : b-1 ≤ x) (xm : x < m) (mu : m < u) (uj : u = m+j) :
    Go T (b-2) (u+1) (12,u+1,filled b u f w m x u)
      (6,m,entry b u f w m x (m+1)) (1+(j+2)) := by
  have a12 : Go T (b-2) (u+1) (12,u+1,filled b u f w m x u)
      (1,u,filled b u f w m x u) 1 := by
    have he : filled b u f w m x u (u+1) = false := by
      unfold filled
      rw [ite_eq_right (by omega), fu]
    exact Go.one h121 (by decide) (by decide) (by omega) (by omega)
      (by simp) he he (fun _ _ => rfl)
  have a1 : Go T (b-2) (u+1) (1,u,filled b u f w m x u)
      (12,m+1,filled b u f w m x m) (j+1) := by
    refine Go.scan (x := m) h1 h112 (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega) (by simp; omega) rfl ?_ ?_ ?_ ?_
    all_goals
      intros
      cases w <;> simp only [filled, strip, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte] at * <;>
        split <;> first | rfl | omega |
          (simp only [decide_eq_true_iff, decide_eq_false_iff_not, decide_eq_decide]; omega)
  exact (a12.join a1 rfl).join (release h126 bx xm le_rfl mu) (by omega)


end PaddedTrace


open PaddedTrace

theorem Conjectures.Goldbach.TmPaddedInnerDivision : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (b r : Bool) (s : Fin 18) => some (b,r,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (b,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then b else z.2.2 i)
    let seg := fun (inner : Bool) (l h : ℤ) (c z : Z) (k : ℕ) =>
      ∃ w : ℕ → Z, w 0 = c ∧ w k = z ∧ ∀ j : ℕ, j < k →
        let u := w j
        tick u = some (w (j+1)) ∧ l ≤ u.2.1 ∧ u.2.1 ≤ h ∧
          u.1 ≠ 3 ∧ (inner = true → u.1 ≠ 10)
    ∀ (w : Bool),
    T 6 w = a true false 6 → T 6 (!w) = a true false 7 →
    T 7 true = a false false 7 → T 7 false = a false false 8 →
    T 8 true = a false true 11 → T 8 false = a false true 0 →
    T 11 false = a true true 11 → T 11 true = a (!w) true 5 →
    T 5 true = a w true 5 → T 5 false = a w true 12 →
    T 12 true = a false false 6 → T 12 false = a false false 1 →
    T 1 w = a true false 1 → T 1 (!w) = a (!w) true 12 →
    T 0 false = a true true 0 → T 0 true = a false true 10 →
    ∀ (b : ℤ) (n : ℕ) (f : ℤ → Bool), f (b-2) = false → f (b+n+1) = false →
    let m := fun j : ℕ => b+((n-j:ℕ):ℤ)
    let rem := fun j : ℕ => (n-j) % j
    let work := fun j s : ℕ =>
      (∑ t ∈ Finset.Ico s (n-j),
        (2*t+2*(t % j)+7+(if t % j+1=j then j+2 else 0))) + rem j + 2*(n-j+1) + 3
    let band := fun j s : ℕ => fun i : ℤ =>
      if b-1 ≤ i ∧ i ≤ b+n then
        let h := m j+1+(s % j:ℕ)
        decide (i ≠ m j-s-1 ∧ i ≠ h ∧
          (if w then i ≠ m j else i ≤ m j ∨ h < i))
      else f i
    let enter := fun j s : ℕ => ((6,m j+(s % j:ℕ),band j s) : Z)
    let exit := fun j : ℕ =>
      ((10,m j+1,fun i : ℤ => if b-1 ≤ i ∧ i ≤ b+n then
        decide (i ≠ m j ∧ i ≠ m j+1+(rem j:ℤ)) else f i) : Z)
    ∀ j t : ℕ, 1 ≤ j → j < n → t ≤ n-j →
      seg true (b-2) (b+n+1) (enter j t) (exit j) (work j t)) := by
  intro T Z a tick seg w h6 h67 h7 h78 h811 h80 h11 h115 h5 h512 h126 h121 h1 h112 h0 h010
    b n f fl fu m rem work band enter exit j t hj hn ht
  have hm : m j = b + ((n-j : ℕ) : ℤ) := rfl
  have hu : b+n = m j + (j : ℤ) := by omega
  change Go T (b-2) (b+n+1) (enter j t) (exit j) (work j t)
  induction ht using Nat.decreasingInduction with
  | self =>
    let x := m j - ((n-j : ℕ) : ℤ) - 1
    let h := m j + 1 + (rem j : ℤ)
    have xb : x = b-1 := by unfold x; omega
    have hr : rem j < j := Nat.mod_lt _ hj
    have hh : h ≤ b+n := by unfold h; omega
    have first := restore (b := b) (f := f) (m := m j) (t := n-j) (r := rem j)
      h6 h67 h7 h78 xb.ge rfl rfl hh
    have last := finish (m := m j) (t := n-j) h80 h0 h010 fl xb rfl
      (show m j < h by unfold h; omega) hh
    refine first.join last ?_
    simp only [work, Finset.Ico_self, Finset.sum_empty]
    omega
  | of_succ t ht ih =>
    let x := m j - (t : ℤ) - 1
    let h := m j + 1 + ((t % j : ℕ) : ℤ)
    have bx : b ≤ x := by unfold x; omega
    have xm : x-1 < m j := by unfold x; omega
    have hr : t % j < j := Nat.mod_lt _ hj
    have hh : h ≤ b+n := by unfold h; omega
    have first := restore (b := b) (f := f) (m := m j) (t := t) (r := t % j)
      h6 h67 h7 h78 (show b-1 ≤ x by omega) rfl rfl hh
    have next := advance (f := f) (m := m j) (t := t) (r := t % j)
      h811 h11 h115 h5 h512 bx rfl rfl hh
    have tail : Go T (b-2) (b+n+1) (12,h+1,filled b (b+n) f w (m j) (x-1) h)
        (enter j (t+1)) (1+(if t % j+1=j then j+2 else 0)) := by
      change Go T _ _ _ (6,m j + (((t+1) % j : ℕ) : ℤ),
        entry b (b+n) f w (m j) (m j - ((t+1 : ℕ) : ℤ) - 1)
          (m j + 1 + (((t+1) % j : ℕ) : ℤ))) _
      rw [show m j - ((t+1 : ℕ) : ℤ) - 1 = x-1 by unfold x; omega, ← Nat.mod_add_mod]
      by_cases hz : t % j + 1 = j
      · have he : h = b+n := by unfold h; omega
        rw [ite_eq_left hz, hz, Nat.mod_self, show ((0 : ℕ) : ℤ) = 0 by rfl, add_zero, add_zero, he]
        exact wrap h126 h121 h1 h112 fu (by omega) xm (by omega) hu
      · rw [ite_eq_right hz, Nat.mod_eq_of_lt (show t % j + 1 < j by omega),
          show m j + ((t % j + 1 : ℕ) : ℤ) = h by unfold h; omega,
          show m j + 1 + ((t % j + 1 : ℕ) : ℤ) = h+1 by unfold h; omega]
        exact release h126 (by omega) xm (by unfold h; omega) (by unfold h; omega)
    refine ((first.join next rfl).join tail rfl).join ih ?_
    unfold work
    rw [Finset.sum_eq_sum_Ico_succ_bot ht]
    omega
