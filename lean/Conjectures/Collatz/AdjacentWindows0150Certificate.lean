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

def holds (d : ℕ) (s t : State) : Prop :=
  s.1 = 1 ∧ t.1 = 1 ∧ height t ≤ height s + d ∧ height s ≤ height t + d

instance (d : ℕ) (s t : State) : Decidable (holds d s t) := by
  unfold holds
  infer_instance

def hits (fuel base : ℕ) (i : ℕ) : Bool :=
  height (run fuel (base+i)) == height (run fuel (base+i+1))

def pair (fuel d n : ℕ) : Bool × ℕ :=
  let s := fast fuel (n,0,0)
  let t := fast fuel (n+1,0,0)
  (decide (holds d s t), if height s == height t then 1 else 0)

def scan (fuel d base len : ℕ) : Bool × ℕ :=
  Nat.rec (motive := fun _ => Bool × ℕ) (true,0)
    (fun i r =>
      let p := pair fuel d (base+i)
      (r.1 && p.1, r.2 + p.2)) len

theorem scan_spec (fuel d base len : ℕ) :
    ((scan fuel d base len).1 = true ↔
      ∀ i < len, holds d (run fuel (base+i)) (run fuel (base+i+1))) ∧
    (scan fuel d base len).2 = ((List.range len).filter (hits fuel base)).length := by
  induction len with
  | zero => simp [scan]
  | succ len ih =>
    have he : scan fuel d base (len+1) =
        ((scan fuel d base len).1 && (pair fuel d (base+len)).1,
         (scan fuel d base len).2 + (pair fuel d (base+len)).2) := rfl
    rw [he,List.range_succ,List.filter_append,List.length_append,
      Nat.forall_lt_succ_right]
    simp [List.filter,ih.1,ih.2,pair,hits,fast_run]
    split <;> simp_all
    next hn => rw [beq_eq_false_iff_ne.mpr hn]; rfl

theorem join (fuel d base l k a b : ℕ)
    (h : scan fuel d base l = (true,a))
    (g : scan fuel d (base+l) k = (true,b)) :
    scan fuel d base (l+k) = (true,a+b) := by
  suffices ∀ j, scan fuel d base (l+j) =
       ((scan fuel d (base+l) j).1,a+(scan fuel d (base+l) j).2) by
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

theorem pair_congr (fuel f d n m c : ℕ)
    (hs : (run fuel n).1 = (run f m).1)
    (ht : (run fuel (n+1)).1 = (run f (m+1)).1)
    (ha : height (run fuel n) = c + height (run f m))
    (hb : height (run fuel (n+1)) = c + height (run f (m+1))) :
    pair fuel d n = pair f d m := by
  have he : holds d (run fuel n) (run fuel (n+1)) ↔ holds d (run f m) (run f (m+1)) := by
    simp [holds,hs,ht,ha,hb, Nat.add_assoc]
  simp [pair,fast_run,he,ha,hb]

def shortcut (fuel d n : ℕ) : Bool × ℕ :=
  if 3 ≤ fuel ∧ 4 < n ∧ n % 8 = 4 then ((fast fuel (n,0,0)).1 == 1, 1)
  else if 2 ≤ fuel ∧ 1 < n ∧ n % 4 = 1 then pair (fuel-2) d (3*(n/4)+1)
  else pair fuel d n

theorem shortcut_eq (fuel d n : ℕ) : shortcut fuel d n = pair fuel d n := by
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
      exact (pair_congr _ _ _ _ _ 3 e.1 e.2.1 e.2.2.1 e.2.2.2).symm
  · rfl

def sweep (fuel d base len : ℕ) : Bool × ℕ :=
  Nat.rec (motive := fun _ => Bool × ℕ) (true,0)
    (fun i r =>
      let p := shortcut fuel d (base+i)
      (r.1 && p.1, r.2 + p.2)) len

theorem sweep_eq (fuel d base len : ℕ) : sweep fuel d base len = scan fuel d base len := by
  simp only [sweep,scan,shortcut_eq]

theorem combine (fuel d base l k a b : ℕ)
    (h : sweep fuel d base l = (true,a))
    (g : sweep fuel d (base+l) k = (true,b)) :
    sweep fuel d base (l+k) = (true,a+b) := by
  rw [sweep_eq] at *
  exact join _ _ _ _ _ _ _ h g

theorem certify (fuel base top len z d x y w t : ℕ)
    (bounds : top + 1 = base + len)
    (covers : sweep fuel d base len = (true,z))
    (hx : height (fast fuel (x,0,0)) = height (fast fuel (y,0,0)) + d)
    (hw : height (fast fuel (w,0,0)) = height (fast fuel (t,0,0)) + d) :
    let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
    let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel
    let H := fun n : Nat => (run fuel n).2.1 + (run fuel n).2.2
    let A := fun n : Nat => H (n+1) ≤ H n + d ∧ H n ≤ H (n+1) + d
    (∀ n : Nat, base ≤ n → n ≤ top → (run fuel n).1 = 1 ∧ (run fuel (n+1)).1 = 1 ∧ A n) ∧ H x = H y + d ∧ H w = H t + d ∧ ((List.range len).filter (fun i => H (base+i) == H (base+i+1))).length = z := by
  rw [sweep_eq] at covers
  have hs := scan_spec fuel d base len
  rw [covers] at hs
  simp only [fast_run] at hx hw
  refine ⟨?_,hx,hw,hs.2.symm⟩
  intro n hlo hhi
  have h := hs.1.mp rfl (n-base) (by omega)
  rw [Nat.add_sub_of_le hlo] at h
  exact h

end CollatzWindow

namespace Adjacent0150

private theorem part307201 : CollatzWindow.sweep 500 318 307201 128 = (true,64) := by
  decide +kernel

private theorem part307329 : CollatzWindow.sweep 500 318 307329 128 = (true,56) := by
  decide +kernel

private theorem part307457 : CollatzWindow.sweep 500 318 307457 128 = (true,60) := by
  decide +kernel

private theorem part307585 : CollatzWindow.sweep 500 318 307585 128 = (true,62) := by
  decide +kernel

private theorem part307713 : CollatzWindow.sweep 500 318 307713 128 = (true,59) := by
  decide +kernel

private theorem part307841 : CollatzWindow.sweep 500 318 307841 128 = (true,63) := by
  decide +kernel

private theorem part307969 : CollatzWindow.sweep 500 318 307969 128 = (true,62) := by
  decide +kernel

private theorem part308097 : CollatzWindow.sweep 500 318 308097 128 = (true,57) := by
  decide +kernel

private theorem part308225 : CollatzWindow.sweep 500 318 308225 128 = (true,54) := by
  decide +kernel

private theorem part308353 : CollatzWindow.sweep 500 318 308353 128 = (true,57) := by
  decide +kernel

private theorem part308481 : CollatzWindow.sweep 500 318 308481 128 = (true,61) := by
  decide +kernel

private theorem part308609 : CollatzWindow.sweep 500 318 308609 128 = (true,67) := by
  decide +kernel

private theorem part308737 : CollatzWindow.sweep 500 318 308737 128 = (true,62) := by
  decide +kernel

private theorem part308865 : CollatzWindow.sweep 500 318 308865 128 = (true,58) := by
  decide +kernel

private theorem part308993 : CollatzWindow.sweep 500 318 308993 128 = (true,63) := by
  decide +kernel

private theorem part309121 : CollatzWindow.sweep 500 318 309121 128 = (true,62) := by
  decide +kernel

end Adjacent0150

theorem Conjectures.Collatz.AdjacentWindows0150Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let H := fun n : Nat => (run 500 n).2.1 + (run 500 n).2.2; let A := fun n : Nat => H (n+1) ≤ H n + 318 ∧ H n ≤ H (n+1) + 318; (∀ n : Nat, 307201 ≤ n → n ≤ 309248 → (run 500 n).1 = 1 ∧ (run 500 (n+1)).1 = 1 ∧ A n) ∧ H 308071 = H 308072 + 318 ∧ H 308071 = H 308070 + 318 ∧ ((List.range 2048).filter (fun i => H (307201+i) == H (307201+i+1))).length = 967) := by
  exact CollatzWindow.certify 500 307201 309248 2048 967 318 308071 308072 308071 308070 (by decide)
    (CollatzWindow.combine 500 318 307201 1024 1024 483 484
      (CollatzWindow.combine 500 318 307201 512 512 242 241
        (CollatzWindow.combine 500 318 307201 256 256 120 122
          (CollatzWindow.combine 500 318 307201 128 128 64 56
            Adjacent0150.part307201 Adjacent0150.part307329)
          (CollatzWindow.combine 500 318 307457 128 128 60 62
            Adjacent0150.part307457 Adjacent0150.part307585))
        (CollatzWindow.combine 500 318 307713 256 256 122 119
          (CollatzWindow.combine 500 318 307713 128 128 59 63
            Adjacent0150.part307713 Adjacent0150.part307841)
          (CollatzWindow.combine 500 318 307969 128 128 62 57
            Adjacent0150.part307969 Adjacent0150.part308097)))
      (CollatzWindow.combine 500 318 308225 512 512 239 245
        (CollatzWindow.combine 500 318 308225 256 256 111 128
          (CollatzWindow.combine 500 318 308225 128 128 54 57
            Adjacent0150.part308225 Adjacent0150.part308353)
          (CollatzWindow.combine 500 318 308481 128 128 61 67
            Adjacent0150.part308481 Adjacent0150.part308609))
        (CollatzWindow.combine 500 318 308737 256 256 120 125
          (CollatzWindow.combine 500 318 308737 128 128 62 58
            Adjacent0150.part308737 Adjacent0150.part308865)
          (CollatzWindow.combine 500 318 308993 128 128 63 62
            Adjacent0150.part308993 Adjacent0150.part309121))))
    (by decide +kernel) (by decide +kernel)
