import Mathlib
namespace CollatzClock

abbrev State := ℕ × ℕ × ℕ

def step (s : State) : State :=
  if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2)
  else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)

def run (fuel n : ℕ) : State :=
  Nat.rec (motive := fun _ => State) (n, 0, 0) (fun _ s => step s) fuel

/-- Truncated runs are allowed. No stopping-time hypothesis is needed. -/
theorem envelope (fuel n : ℕ) (hn : 0 < n) :
    let s := run fuel n
    0 < s.1 ∧ 3 ^ s.2.2 * n ≤ 2 ^ s.2.1 * s.1 ∧
      2 ^ s.2.1 * s.1 ≤ 2 ^ (2 * s.2.2) * n := by
  induction fuel with
  | zero => simpa [run] using hn
  | succ k ih =>
    rw [show run (k+1) n = step (run k n) from rfl]
    generalize run k n = s at *
    obtain ⟨x,t,b⟩ := s
    change 0 < x ∧ 3 ^ b * n ≤ 2 ^ t * x ∧ 2 ^ t * x ≤ 2 ^ (2*b) * n at ih
    obtain ⟨hx,hl,hu⟩ := ih
    simp only [step]
    split
    · exact ⟨hx,hl,hu⟩
    · split
      · have e : 2 * (x / 2) = x := by omega
        simp only [pow_succ, mul_assoc, e]
        exact ⟨by omega,hl,hu⟩
      · have e : 2 * ((3*x+1) / 2) = 3*x+1 := by omega
        simp only [pow_succ, mul_assoc,e, Nat.mul_add, pow_add]
        refine ⟨by omega, ?_, ?_⟩
        · nlinarith [Nat.zero_le (2^t)]
        · nlinarith [Nat.mul_le_mul_left (2^t) hx]



theorem upper (fuel n r : ℕ) (hn : 0 < n) (hs : n < 2^(r+1)) :
    (run fuel n).2.1 ≤ r + 2 * (run fuel n).2.2 := by
  obtain ⟨hx,_,hu⟩ := envelope fuel n hn
  have ht : 2 ^ (run fuel n).2.1 < 2 ^ (2 * (run fuel n).2.2 + (r+1)) := by
    rw [pow_add]
    exact lt_of_le_of_lt ((Nat.le_mul_of_pos_right _ hx).trans hu)
      (Nat.mul_lt_mul_of_pos_left hs (by positivity))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp ht
  omega

theorem nested (fuel n r : ℕ) (hn : 0 < n) (hs : n < 2^(r+1))
    (h : (run fuel n).2.2 ≤ 2*r) :
    (run fuel n).2.1 + (run fuel n).2.2 ≤ 7*r := by
  have := upper fuel n r hn hs
  omega

def full (f : ℕ → State) (H i : ℕ) : Bool :=
  decide ((f i).2.1 + (f i).2.2 ≤ H)

def oddCut (f : ℕ → State) (U i : ℕ) : Bool :=
  decide ((f i).2.2 ≤ U)

theorem filter_inter (fuel r : ℕ) (x : ℕ → ℕ) (xs : List ℕ)
    (bounds : ∀ i ∈ xs, 0 < x i ∧ x i < 2 ^ (r+1)) :
    let f := fun i => run fuel (x i)
    (xs.filter (fun i => full f (7*r) i && oddCut f (2*r) i)) =
       xs.filter (oddCut f (2*r)) := by
  dsimp only
  refine List.filter_congr ?_
  intro i hi
  simp only [full, oddCut]
  by_cases h : (run fuel (x i)).2.2 ≤ 2*r
  · simp [h,nested fuel (x i) r (bounds i hi).1 (bounds i hi).2 h]
  · simp [h]



/-- Each threshold is counted only once. The intersection count is forced. -/
theorem certify (fuel r base stride len a b : ℕ)
    (hbase : 0 < base)
    (hsize : base + stride * (len - 1) < 2 ^ (r+1))
    (hr : ∀ i < len, (run fuel (base + stride * i)).1 = 1)
    (hh : ((List.range len).filter
      (full (fun i => run fuel (base + stride * i)) (7*r))).length = a)
    (hu : ((List.range len).filter
      (oddCut (fun i => run fuel (base + stride * i)) (2*r))).length = b) :
    let w := fun i => run fuel (base + stride * i)
    let h := full w (7*r)
    let u := oddCut w (2*r)
    let xs := List.range len
    (∀ i < len, (w i).1 = 1) ∧ (xs.filter h).length = a ∧
       (xs.filter u).length = b ∧ (xs.filter (fun i => h i && u i)).length = b := by
  refine ⟨hr,hh,hu,?_⟩
  rw [filter_inter fuel r (fun i => base + stride * i) (List.range len)]
  · exact hu
  · intro i hi
    have := List.mem_range.mp hi
    exact ⟨by omega, lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) hsize⟩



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



def audit (fuel H U base stride len : ℕ) : Bool × ℕ × ℕ :=
  Nat.rec (motive := fun _ => Bool × ℕ × ℕ) (true,0,0) (fun i t =>
    let s := fast fuel (base + stride*i,0,0)
    (t.1 && s.1 == 1, t.2.1 + if s.2.1 + s.2.2 ≤ H then 1 else 0,
      t.2.2 + if s.2.2 ≤ U then 1 else 0)) len

theorem audit_spec (fuel H U base stride len : ℕ) :
    let f := fun i => run fuel (base + stride*i)
    let t := audit fuel H U base stride len
    (t.1 = true ↔ ∀ i < len, (f i).1 = 1) ∧
    t.2.1 = ((List.range len).filter (full f H)).length ∧
    t.2.2 = ((List.range len).filter (oddCut f U)).length := by
  induction len with
  | zero => simp [audit]
  | succ len ih =>
    let f := fun i => run fuel (base + stride*i)
    let t := audit fuel H U base stride len
    have he : audit fuel H U base stride (len+1) =
        (t.1 && (f len).1 == 1,
         t.2.1 + if (f len).2.1 + (f len).2.2 ≤ H then 1 else 0,
         t.2.2 + if (f len).2.2 ≤ U then 1 else 0) := by
      dsimp only [f]
      simp only [← fast_run]
      rfl
    dsimp only
    rw [he,List.range_succ,List.filter_append,List.filter_append,
      List.length_append,List.length_append,Nat.forall_lt_succ_right]
    obtain ⟨ha,hb,hc⟩ := ih
    simp [List.filter, t, ha, hb,hc, f, full,oddCut]
    constructor <;> split <;> simp_all only [decide_true, decide_false, not_false_eq_true, decide_eq_false, List.length_cons,List.length_nil]



/-- Join adjacent certified progressions without unfolding either block. -/
theorem audit_add (fuel H U base stride l k : ℕ) :
    let left := audit fuel H U base stride l
    let right := audit fuel H U (base + stride*l) stride k
    audit fuel H U base stride (l+k) =
      (left.1 && right.1, left.2.1 + right.2.1, left.2.2 + right.2.2) := by
  induction k with
  | zero => simp [audit]
  | succ k ih =>
    rw [← Nat.add_assoc l k 1]
    dsimp only [audit] at *
    rw [ih]
    simp only [Nat.mul_add, ← Nat.add_assoc, Bool.and_assoc]

theorem audit_merge (fuel H U base stride l k a b c d : ℕ)
    (hl : audit fuel H U base stride l = (true,a,b))
    (hr : audit fuel H U (base + stride*l) stride k = (true,c,d)) :
    audit fuel H U base stride (l+k) = (true,a+c,b+d) := by
  rw [audit_add]
  simp only [hl,hr, Bool.true_and]



/-- A single Boolean and the two marginal counts suffice for all four conclusions. -/
theorem check (fuel r base stride len H U a b : ℕ)
    (hbase : 0 < base)
    (hsize : base + stride * (len - 1) < 2 ^ (r+1))
    (hH : H = 7*r) (hU : U = 2*r)
    (h : audit fuel H U base stride len = (true,a,b)) :
    let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1)
    let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel
    let w := fun i : Nat => run fuel (base+stride*i)
    let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ H)
    let u := fun i : Nat => decide ((w i).2.2 ≤ U)
    let xs := List.range len
    (∀ i : Nat, i < len → (w i).1 = 1) ∧ (xs.filter h).length = a ∧ (xs.filter u).length = b ∧ (xs.filter (fun i => h i && u i)).length = b := by
  subst H U
  have he := audit_spec fuel (7*r) (2*r) base stride len
  dsimp only at he
  rw [h] at he
  exact certify fuel r base stride len a b hbase hsize (he.1.mp rfl) he.2.1.symm he.2.2.symm

end CollatzClock

theorem Conjectures.Collatz.TwoClocks0019Certificate : (by
  exact let step := fun s : Nat × Nat × Nat => if s.1 = 1 then s else if s.1 % 2 = 0 then (s.1 / 2, s.2.1 + 1, s.2.2) else ((3 * s.1 + 1) / 2, s.2.1 + 1, s.2.2 + 1); let run := fun fuel n : Nat => Nat.rec (motive := fun _ => Nat × Nat × Nat) (n, 0, 0) (fun _ s => step s) fuel; let w := fun i : Nat => run 500 (2055+32*i); let h := fun i : Nat => decide ((w i).2.1 + (w i).2.2 ≤ 77); let u := fun i : Nat => decide ((w i).2.2 ≤ 22); let xs := List.range 64; (∀ i : Nat, i < 64 → (w i).1 = 1) ∧ (xs.filter h).length = 19 ∧ (xs.filter u).length = 16 ∧ (xs.filter (fun i => h i && u i)).length = 16) := by
  exact CollatzClock.check 500 11 2055 32 64 77 22 19 16 (by decide) (by decide)
    rfl rfl (by decide +kernel)
