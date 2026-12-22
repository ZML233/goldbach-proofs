import Conjectures.Goldbach.TmMaskedScatterAndCleanup.Sweep
open SweepTape
set_option maxHeartbeats 3000000 in

theorem Conjectures.Goldbach.TmMaskedScatterAndCleanup : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let writeSet := fun (r : ℕ) (D : ℕ → Bool) (x : ℤ) =>
      decide (3 ≤ x ∧ x < (r : ℤ)) && D x.toNat
    ∀ (r : ℕ) (D : ℕ → Bool), 4 ≤ r → D 3 = true →
      (∀ i, 3 ≤ i → i+1 < r → D i = false → D (i+1) = true) →
      let k := r+5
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
        ∀ f : ℤ → Bool, f 0 = false →
          let g := fun x : ℤ =>
            if 0 < x ∧ x < (r : ℤ) then (writeSet r D x && f (r : ℤ)) else f x
          ∃ z : ℕ → State,
            z 0 = (q,0,f) ∧ z (2*r) = (q,0,g) ∧
            (∀ t, t < 2*r → stepAt (z t) = some (z (t+1))) ∧
            (∀ t, 0 < t → t < 2*r → (z t).1 ≠ q) ∧
            (∀ t, t ≤ 2*r → (z t).2.1 = if t ≤ r then (t : ℤ) else 2*(r : ℤ)-t)) := by
  classical
  intro _ _ _ _ W r D hr h3 hn
  let F (j : ℕ) : Fin (r+5) := ⟨min j r,by omega⟩
  let C (b l : Bool) : Fin (r+5) := ⟨r+1+2*b.toNat+l.toNat,by cases b <;> cases l <;> simp <;> omega⟩
  let A (j : ℕ) := decide (0 < j) && !W r D j
  let out (b l v : Bool) := some ((!v && b),false,if l && v then F 0 else C b v)
  let op (i : Fin (r+5)) (v : Bool) :=
    if i.val < r then some (A i.val,true,F (i.val+1))
    else if i.val = r then some (v,false,C v false)
    else out (decide (r+3 ≤ i.val)) (decide (i.val=r+2 ∨ i.val=r+4)) v
  let M : SweepTape.Machine (r+5) := fun i => (op i false, op i true)
  have rule (i v) : read M i v = op i v := by cases v <;> rfl
  have ret (b l v) : read M (C b l) v = out b l v := by
    rw [rule]; cases b <;> cases l <;> simp (config := {arith := true}) [op,C]
  refine ⟨M,F 0,?_⟩
  intro _ _ _ f h0 g
  let b := f r
  let L (j : ℕ) := if j+1 < r then A (j+1) else false
  let B (j : ℕ) := if j=0 then F 0 else C b (L j)
  have b0 : B 0 = F 0 := by simp [B]
  have ne (v w) : C v w ≠ F 0 := by
    intro eq; have := congrArg Fin.val eq; simp [C,F] at this
  have mask (j : ℕ) (hp : 0 < j) (hj : j < r) :
      (L j && A j) = decide (j=1) := by
    by_cases e : j=1
    · subst j; simp [L,A,W,show 2 < r by omega]
    rw [decide_eq_false e]
    by_cases l : j+1 < r
    · unfold L; rw [if_pos l]
      by_cases e2 : j=2
      · subst j; simp [A,W,h3,show (3:ℤ) < r by omega] <;> omega
      have a : 3 ≤ (j:ℤ) ∧ (j:ℤ)<r := by omega
      have c : 3 ≤ (↑(j+1 : ℕ):ℤ) ∧ (↑(j+1 : ℕ):ℤ)<r := by omega
      unfold A W
      rw [decide_eq_true c, decide_eq_true a, Int.toNat_natCast, Int.toNat_natCast]
      cases hd : D j
      · rw [hn j (by omega) l hd]; simp
      · simp
    · simp [L,l]
  have H := sweep (r:=r) (by omega) M F B f (fun x => A x.toNat) g
  rw [b0] at H
  apply H
  · simp [A,h0]
  · simp [g]
  · intro x hx; simp [g,show ¬(0<x ∧ x<r) by omega]
  · intro j hj
    rw [rule]; unfold op
    rw [show (F j).val = j from min_eq_left hj.le, if_pos hj,Int.toNat_natCast]
  · rw [rule]; unfold op
    rw [show (F r).val = r from min_eq_left le_rfl, if_neg (by omega),if_pos rfl]
    simp [B,L,show r-1≠0 by omega,show ¬(r-1+1<r) by omega,b]
  · intro j hp hj
    rw [show B j = C b (L j) from if_neg (by omega),Int.toNat_natCast,ret]
    have hg : g j = (!A j && b) := by
      simp [g,show (0:ℤ)<j ∧ (j:ℤ)<r by omega,A,hp,b]
    rw [hg]; unfold out; rw [mask j hp hj]
    by_cases e : j=1
    · subst j; simp [B]
    · simp [B,L,e,show j-1 ≠ 0 by omega,show j-1+1=j by omega,hj]
  · intro j hj hle eq
    have := congrArg Fin.val eq; simp [F,min_eq_left hle] at this; omega
  · intro j hj _
    rw [show B j = C b (L j) from if_neg (by omega)]
    exact ne _ _
