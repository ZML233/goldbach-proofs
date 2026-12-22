import Conjectures.Goldbach.TmReentrantToggleExcursion.Lower
import Mathlib.Tactic.Choose
open SweepTape
set_option maxHeartbeats 3000000 in

theorem Conjectures.Goldbach.TmReentrantToggleExcursion : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let data := fun (r h : ℕ) (a b : Bool) (x : ℤ) =>
      if x = (r : ℤ) then b else if x = (h : ℤ) then a else false
    let cycle := fun (r h k T : ℕ) =>
      ∃ (M : Machine k) (q : Fin k),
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
        ∀ a b : Bool, ∃ z : ℕ → State,
          (∀ t, t < T → stepAt (z t) = some (z (t+1))) ∧
          z 0 = (q,0,data r h a b) ∧ z T = (q,0,data r h (Bool.xor a b) b) ∧
          (∀ t, 0 < t → t < T → (z t).1 ≠ q)
    ∀ r h : ℕ, 2 ≤ h → h+1 < r →
      cycle r h (r+6) (2*r) ∧ (∀ k T, cycle r h k T → 2*r ≤ T)) := by
  classical
  intro _ _ _ _ D cycle r h hh hr
  constructor
  · let F (j : ℕ) : Fin (r+6) := ⟨min j r,by omega⟩
    let C (b : Bool) : Fin (r+6) := ⟨r+1+b.toNat,by cases b <;> simp <;> omega⟩
    let X (b : Bool) : Fin (r+6) := ⟨r+3+b.toNat,by cases b <;> simp <;> omega⟩
    let S : Fin (r+6) := ⟨r+5,by omega⟩
    let A (j : ℕ) (v : Bool) := if j=h then v else decide (1 < j ∧ j ≠ h+1)
    let op (i : Fin (r+6)) (v : Bool) :=
      if i.val < r then some (A i.val v,true,F (i.val+1))
      else if i.val = r then some (v,false,C v)
      else if i.val ≤ r+2 then some (false,false,if v then i else X (decide (i.val=r+2)))
      else if i.val ≤ r+4 then some (Bool.xor v (decide (i.val=r+4)),false,S)
      else some (false,false,if v then S else F 0)
    let M : SweepTape.Machine (r+6) := fun i => (op i false,op i true)
    have rule (i v) : read M i v = op i v := by cases v <;> rfl
    have rc (b v) : read M (C b) v = some (false,false,if v then C b else X b) := by
      rw [rule]; cases b <;> simp (config := {arith := true}) [op,C]
    have rx (b v) : read M (X b) v = some (Bool.xor v b,false,S) := by
      rw [rule]; cases b <;> simp (config := {arith := true}) [op,X]
    have rs (v) : read M S v = some (false,false,if v then S else F 0) := by
      rw [rule]; simp (config := {arith := true}) [op,S]
    refine ⟨M,F 0,?_⟩
    intro _ _ _ a b
    let B (j : ℕ) := if j=0 then F 0 else if j<h then S else if j=h then X b else C b
    let f := D r h a b
    let g := D r h (Bool.xor a b) b
    let m (x : ℤ) := A x.toNat (f x)
    have e : B 0 = F 0 := by simp [B]
    have H := sweep (r:=r) (by omega) M F B f m g
    suffices result : ∃ z : ℕ → SweepTape.State (r+6),
        z 0 = (F 0,0,f) ∧ z (2*r) = (B 0,0,g) ∧
        (∀ t, t < 2*r → step M (z t) = some (z (t+1))) ∧
        (∀ t, 0 < t → t < 2*r → (z t).1 ≠ F 0) ∧
        (∀ t, t ≤ 2*r → (z t).2.1 = if t ≤ r then (t : ℤ) else 2*(r : ℤ)-t) by
      obtain ⟨z,i,o,y,t,_⟩ := result
      rw [e] at o; exact ⟨z,y,i,o,t⟩
    apply H
    · simp [m,A,f,D,show h≠0 by omega,show (0:ℤ)≠r by omega,show (0:ℤ)≠h by omega,show (0:ℕ)≠h by omega]
    · simp [g,f,D,show h≠0 by omega,show (0:ℤ)≠r by omega,show (0:ℤ)≠h by omega,show (0:ℕ)≠h by omega]
    · intro x hx; simp [g,f,D,show x≠(h:ℤ) by omega]
    · intro j hj
      rw [rule]; unfold op m
      rw [show (F j).val = j from min_eq_left hj.le,if_pos hj,Int.toNat_natCast]
    · rw [rule]; unfold op
      rw [show (F r).val = r from min_eq_left le_rfl, if_neg (by omega),if_pos rfl]
      simp [B,f,D,show r-1≠0 by omega, show ¬ r-1<h by omega,show r-1 ≠ h by omega]
    · intro j hp hj
      have jn : (j:ℤ) ≠ r := by omega
      unfold m; rw [Int.toNat_natCast]
      rcases lt_trichotomy j h with l|eq|gt
      · rw [show B j = S by simp [B,l,hp.ne'],rs]
        by_cases e1 : j=1
        · subst j; simp [A,B,g,D,show 1 ≠ h by omega,show (1:ℤ) ≠ r by omega,show (1:ℤ) ≠ h by omega]
        · simp [A,B,g,D,l.ne,show j≠r by omega,show j≠h+1 by omega,show 1<j by omega,
            show j-1≠0 by omega,show j-1<h by omega]
      · subst j; rw [show B h = X b by simp [B,hp.ne'],rx]
        simp [A,f,g,D,show h≠r by omega,B,show h-1≠0 by omega,show h-1<h by omega]
      · rw [show B j = C b by simp [B,hp.ne',gt.not_ge,gt.ne',gt.not_gt],rc]
        by_cases e1 : j=h+1
        · subst j; simp [A,g,D,B,show (h:ℤ)+1≠r by omega,show h≠0 by omega]
        · simp [A,g,D,B,gt.ne',show j≠r by omega,e1,show 1<j by omega,show j-1≠0 by omega,
            show ¬ j-1<h by omega,show j-1≠h by omega]
    · intro j hj hle eq
      have := congrArg Fin.val eq; simp [F,min_eq_left hle] at this; omega
    · intro j hj _ eq
      have a1 := congrArg Fin.val eq
      unfold B at a1
      split_ifs at a1 <;> simp [C,X,S,F] at a1 <;> omega
  · rintro k T ⟨M,q,H⟩
    choose z H' using fun b => H false b
    exact lower M q (r:=r) (l:=h) (by omega) z (fun b => (H' b).1)
      (fun b => (H' b).2.1) (fun b => (H' b).2.2.1)
