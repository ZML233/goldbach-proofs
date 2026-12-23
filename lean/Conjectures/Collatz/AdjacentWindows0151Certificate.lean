import Mathlib

-- Helper route reused from the verified TwoClocks0019Certificate and
-- AdjacentWindows0003Certificate modules; ordinary-clock source: SatoriYoukai.
namespace CollatzClock

abbrev State := ℕ × ℕ × ℕ

def step (s : State) : State :=
  if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

def run (fuel n : ℕ) : State :=
  Nat.rec (motive := fun _ => State) (n, 0, 0) (fun _ s => step s) fuel

def fast (fuel : ℕ) : State → State :=
  Nat.rec (motive := fun _ => State → State) id
    (fun _ k s => if s.1 = 1 then s else k (step s)) fuel

theorem fast_one (k : ℕ) (s : State) (h : s.1 = 1) : fast k s = s := by
  cases k with
  | zero => rfl
  | succ k => simp [fast,h]

theorem fast_step (k : ℕ) (s : State) : fast (k+1) s = fast k (step s) := by
  change (if s.1 = 1 then s else fast k (step s)) = _
  split
  · next h => rw [show step s = s by simp [step,h], fast_one k s h]
  · rfl

theorem step_fast (k : ℕ) (s : State) : fast k (step s) = step (fast k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [fast_step, fast_step, ih]

theorem fast_run (k n : ℕ) : fast k (n,0,0) = run k n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fast_step,step_fast,ih]; rfl

end CollatzClock

namespace CollatzWindow

open CollatzClock

def height (s : State) : ℕ := s.2.1 + s.2.2

def holds (u d : ℕ) (s t : State) : Prop :=
  s.1 = 1 ∧ t.1 = 1 ∧ height t ≤ height s + u ∧ height s ≤ height t + d

instance (u d : ℕ) (s t : State) : Decidable (holds u d s t) := by
  unfold holds
  infer_instance

def hits (fuel base : ℕ) (i : ℕ) : Bool :=
  height (run fuel (base+i)) == height (run fuel (base+i+1))

def pair (fuel u d n : ℕ) : Bool × ℕ :=
  let s := fast fuel (n,0,0)
  let t := fast fuel (n+1,0,0)
  (decide (holds u d s t), if height s == height t then 1 else 0)

def scan (fuel u d base len : ℕ) : Bool × ℕ :=
  Nat.rec (motive := fun _ => Bool × ℕ) (true,0)
    (fun i r =>
      let p := pair fuel u d (base+i)
      (r.1 && p.1, r.2 + p.2)) len

theorem scan_spec (fuel u d base len : ℕ) :
    ((scan fuel u d base len).1 = true ↔
      ∀ i < len, holds u d (run fuel (base+i)) (run fuel (base+i+1))) ∧
    (scan fuel u d base len).2 = ((List.range len).filter (hits fuel base)).length := by
  induction len with
  | zero => simp [scan]
  | succ len ih =>
    have he : scan fuel u d base (len+1) =
        ((scan fuel u d base len).1 && (pair fuel u d (base+len)).1,
         (scan fuel u d base len).2 + (pair fuel u d (base+len)).2) := rfl
    rw [he,List.range_succ,List.filter_append,List.length_append,
      Nat.forall_lt_succ_right]
    simp [List.filter,ih.1,ih.2,pair,hits,fast_run]
    split <;> simp_all
    next hn => rw [beq_eq_false_iff_ne.mpr hn]; rfl

theorem join (fuel u d base l k a b : ℕ)
    (h : scan fuel u d base l = (true,a))
    (g : scan fuel u d (base+l) k = (true,b)) :
    scan fuel u d base (l+k) = (true,a+b) := by
  suffices ∀ j, scan fuel u d base (l+j) =
       ((scan fuel u d (base+l) j).1,a+(scan fuel u d (base+l) j).2) by
    rw [this, g]
  intro j
  induction j with
  | zero => rw [Nat.add_zero,h]; rfl
  | succ j ih =>
    rw [← Nat.add_assoc l j 1]
    dsimp only [scan] at *
    rw [ih]
    simp only [← Nat.add_assoc]

theorem shift (fuel n a b : ℕ) :
    fast fuel (n,a,b) = ((run fuel n).1, a + (run fuel n).2.1, b + (run fuel n).2.2) := by
  suffices ∀ s : State, fast fuel (s.1, a+s.2.1, b+s.2.2) =
      ((fast fuel s).1, a+(fast fuel s).2.1, b+(fast fuel s).2.2) by
    simpa only [fast_run,add_zero] using this (n,0,0)
  intro s
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [fast_step,fast_step,← ih]
    congr 1
    simp only [step]
    split_ifs <;> simp [Nat.add_assoc]

theorem halve {n m a b : ℕ} (he : n = 2*m) :
    step (n,a,b) = (m,a+1,b) := by
  simp [step,show n ≠ 1 by omega, show n % 2 = 0 by omega, show n/2=m by omega]

theorem triple {n m a b : ℕ} (ho : 1 < n) (he : 3*n+1 = 2*m) :
    step (n,a,b) = (m,a+1,b+1) := by
  simp [step,show n ≠ 1 by omega, show n % 2 ≠ 0 by omega, he]

theorem coalesce (fuel k : ℕ) (hk : 0 < k) :
    run (fuel+3) (8*k+4) = run (fuel+3) (8*k+4+1) := by
  rw [← fast_run,← fast_run]
  simp only [fast_step]
  rw [halve (n:=8*k+4) (m:=4*k+2) (by omega), halve (n:=4*k+2) (m:=2*k+1) (by omega),
    triple (n:=2*k+1) (m:=3*k+2) (by omega) (by omega),
    triple (n:=8*k+4+1) (m:=12*k+8) (by omega) (by omega),
    halve (n:=12*k+8) (m:=6*k+4) (by omega), halve (n:=6*k+4) (m:=3*k+2) (by omega)]

theorem reduce (fuel k : ℕ) (hk : 0 < k) :
    let a := run (fuel+2) (4*k+1)
    let b := run (fuel+2) (4*k+1+1)
    let s := run fuel (3*k+1)
    let t := run fuel (3*k+1+1)
    a.1 = s.1 ∧ b.1 = t.1 ∧ height a = 3 + height s ∧ height b = 3 + height t := by
  have h₁ : step (step (4*k+1,0,0)) = (3*k+1,2,1) := by
    rw [triple (n:=4*k+1) (m:=6*k+2) (by omega) (by omega),halve (n:=6*k+2) (m:=3*k+1) (by omega)]
  have h₂ : step (step (4*k+1+1,0,0)) = (3*k+1+1,2,1) := by
    rw [halve (n:=4*k+1+1) (m:=2*k+1) (by omega), triple (n:=2*k+1) (m:=3*k+1+1) (by omega) (by omega)]
  dsimp only
  rw [← fast_run (fuel+2), ← fast_run (fuel+2)]
  simp only [fast_step,h₁,h₂,shift,height]
  refine ⟨trivial,trivial,?_,?_⟩ <;> omega

theorem pair_congr (fuel f u d n m c : ℕ)
    (hs : (run fuel n).1 = (run f m).1)
    (ht : (run fuel (n+1)).1 = (run f (m+1)).1)
    (ha : height (run fuel n) = c + height (run f m))
    (hb : height (run fuel (n+1)) = c + height (run f (m+1))) :
    pair fuel u d n = pair f u d m := by
  have he : holds u d (run fuel n) (run fuel (n+1)) ↔ holds u d (run f m) (run f (m+1)) := by
    simp [holds,hs,ht,ha,hb, Nat.add_assoc]
  simp [pair,fast_run,he,ha,hb]

def shortcut (fuel u d n : ℕ) : Bool × ℕ :=
  if 3 ≤ fuel ∧ 4 < n ∧ n % 8 = 4 then ((fast fuel (n,0,0)).1 == 1, 1)
  else if 2 ≤ fuel ∧ 1 < n ∧ n % 4 = 1 then pair (fuel-2) u d (3*(n/4)+1)
  else pair fuel u d n

theorem shortcut_eq (fuel u d n : ℕ) : shortcut fuel u d n = pair fuel u d n := by
  unfold shortcut
  split
  · next h =>
      have he : run fuel n = run fuel (n+1) := by
        have e := coalesce (fuel-3) (n/8) (by omega)
        rwa [show fuel-3+3 = fuel by omega, show 8*(n/8)+4=n by omega] at e
      simp only [pair,fast_run,he]
      ext <;> simp [holds]
      apply Bool.eq_iff_iff.mpr
      simp
  split
  · next h =>
      have e := reduce (fuel-2) (n/4) (by omega)
      rw [show fuel-2+2 = fuel by omega, show 4*(n/4)+1=n by omega] at e
      exact (pair_congr _ _ _ _ _ _ 3 e.1 e.2.1 e.2.2.1 e.2.2.2).symm
  · rfl

def sweep (fuel u d base len : ℕ) : Bool × ℕ :=
  Nat.rec (motive := fun _ => Bool × ℕ) (true,0)
    (fun i r =>
      let p := shortcut fuel u d (base+i)
      (r.1 && p.1, r.2 + p.2)) len

theorem sweep_eq (fuel u d base len : ℕ) : sweep fuel u d base len = scan fuel u d base len := by
  simp only [sweep,scan,shortcut_eq]

theorem combine (fuel u d base l k a b : ℕ)
    (h : sweep fuel u d base l = (true,a))
    (g : sweep fuel u d (base+l) k = (true,b)) :
    sweep fuel u d base (l+k) = (true,a+b) := by
  rw [sweep_eq] at *
  exact join _ _ _ _ _ _ _ _ h g

theorem certify (fuel base top len z u d x y w t : ℕ)
    (bounds : top + 1 = base + len)
    (covers : sweep fuel u d base len = (true,z))
    (hx : height (fast fuel (x,0,0)) = height (fast fuel (y,0,0)) + d)
    (hw : height (fast fuel (w,0,0)) = height (fast fuel (t,0,0)) + u) :
    let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
    let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel
    let H := fun n : Nat => (run fuel n).2.1 + (run fuel n).2.2
    let A := fun n : Nat => H (n+1) ≤ H n + u ∧ H n ≤ H (n+1) + d
    (∀ n : Nat, base ≤ n → n ≤ top → (run fuel n).1 = 1 ∧ (run fuel (n+1)).1 = 1 ∧ A n) ∧ H x = H y + d ∧ H w = H t + u ∧ ((List.range len).filter (fun i => H (base+i) == H (base+i+1))).length = z := by
  rw [sweep_eq] at covers
  have hs := scan_spec fuel u d base len
  rw [covers] at hs
  simp only [fast_run] at hx hw
  refine ⟨?_,hx,hw,hs.2.symm⟩
  intro n hlo hhi
  have h := hs.1.mp rfl (n-base) (by omega)
  rw [Nat.add_sub_of_le hlo] at h
  exact h

end CollatzWindow

namespace Adjacent0151

private theorem part309249 : CollatzWindow.sweep 500 261 318 309249 128 = (true,56) := by
  decide +kernel

private theorem part309377 : CollatzWindow.sweep 500 261 318 309377 128 = (true,56) := by
  decide +kernel

private theorem part309505 : CollatzWindow.sweep 500 261 318 309505 128 = (true,60) := by
  decide +kernel

private theorem part309633 : CollatzWindow.sweep 500 261 318 309633 128 = (true,61) := by
  decide +kernel

private theorem part309761 : CollatzWindow.sweep 500 261 318 309761 128 = (true,66) := by
  decide +kernel

private theorem part309889 : CollatzWindow.sweep 500 261 318 309889 128 = (true,67) := by
  decide +kernel

private theorem part310017 : CollatzWindow.sweep 500 261 318 310017 128 = (true,65) := by
  decide +kernel

private theorem part310145 : CollatzWindow.sweep 500 261 318 310145 128 = (true,60) := by
  decide +kernel

private theorem part310273 : CollatzWindow.sweep 500 261 318 310273 128 = (true,53) := by
  decide +kernel

private theorem part310401 : CollatzWindow.sweep 500 261 318 310401 128 = (true,70) := by
  decide +kernel

private theorem part310529 : CollatzWindow.sweep 500 261 318 310529 128 = (true,60) := by
  decide +kernel

private theorem part310657 : CollatzWindow.sweep 500 261 318 310657 128 = (true,66) := by
  decide +kernel

private theorem part310785 : CollatzWindow.sweep 500 261 318 310785 128 = (true,63) := by
  decide +kernel

private theorem part310913 : CollatzWindow.sweep 500 261 318 310913 128 = (true,58) := by
  decide +kernel

private theorem part311041 : CollatzWindow.sweep 500 261 318 311041 128 = (true,56) := by
  decide +kernel

private theorem part311169 : CollatzWindow.sweep 500 261 318 311169 128 = (true,50) := by
  decide +kernel

end Adjacent0151

theorem Conjectures.Collatz.AdjacentWindows0151Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 261 ∧ H n ≤ H (n+1) + 318; (∀ n : Nat, 309249 ≤ n → n ≤ 311296 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 310271 = H 310272 + 318 ∧ H 309643 = H 309642 + 261 ∧ ((List.range 2048).filter (fun i => H (309249+i) == H (309249+i+1))).length = 967) := by
  exact CollatzWindow.certify 500 309249 311296 2048 967 261 318 310271 310272 309643 309642 (by decide)
    (CollatzWindow.combine 500 261 318 309249 1024 1024 491 476
      (CollatzWindow.combine 500 261 318 309249 512 512 233 258
        (CollatzWindow.combine 500 261 318 309249 256 256 112 121
          (CollatzWindow.combine 500 261 318 309249 128 128 56 56
            Adjacent0151.part309249 Adjacent0151.part309377)
          (CollatzWindow.combine 500 261 318 309505 128 128 60 61
            Adjacent0151.part309505 Adjacent0151.part309633))
        (CollatzWindow.combine 500 261 318 309761 256 256 133 125
          (CollatzWindow.combine 500 261 318 309761 128 128 66 67
            Adjacent0151.part309761 Adjacent0151.part309889)
          (CollatzWindow.combine 500 261 318 310017 128 128 65 60
            Adjacent0151.part310017 Adjacent0151.part310145)))
      (CollatzWindow.combine 500 261 318 310273 512 512 249 227
        (CollatzWindow.combine 500 261 318 310273 256 256 123 126
          (CollatzWindow.combine 500 261 318 310273 128 128 53 70
            Adjacent0151.part310273 Adjacent0151.part310401)
          (CollatzWindow.combine 500 261 318 310529 128 128 60 66
            Adjacent0151.part310529 Adjacent0151.part310657))
        (CollatzWindow.combine 500 261 318 310785 256 256 121 106
          (CollatzWindow.combine 500 261 318 310785 128 128 63 58
            Adjacent0151.part310785 Adjacent0151.part310913)
          (CollatzWindow.combine 500 261 318 311041 128 128 56 50
            Adjacent0151.part311041 Adjacent0151.part311169))))
    (by decide +kernel) (by decide +kernel)
