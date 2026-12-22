import Mathlib

/- Store the reported bit during the return, then bounce once to the left. -/

section
namespace RC
abbrev M (k : ℕ) := Fin k → Option (Bool × Bool × Fin k) × Option (Bool × Bool × Fin k)
abbrev Z (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
def inp (n : ℕ) (b : Bool) (x : ℤ) :=
  if x=(n:ℤ)+2 then b else decide (x=0 ∨ x=(n:ℤ)+1)
def step {k : ℕ} (M : M k) (c : Z k) :=
  (if c.2.2 c.2.1 then (M c.1).2 else (M c.1).1).map fun (w,d,q) =>
   (q,c.2.1 + (if d then 1 else -1 : ℤ),fun i => if i=c.2.1 then w else c.2.2 i)
def signal {k : ℕ} (ans : Bool → Fin k) (c : Z k) := c.2.1=0 ∧ ∃ v, c.1=ans v
def report (k : ℕ) (M : M k) (q : Fin k) (ans : Bool → Fin k) (n : ℕ) (b : Bool) (u : ℕ) (reset : Bool) :=
  ∃ z : ℕ → Z k,
    (∀ t, t < u+2 → step M (z t) = some (z (t+1))) ∧
    z 0 = (q,0,inp n b) ∧
    (∀ t, t < u → ¬ signal ans (z t)) ∧
    z u = (ans b,0,inp n b) ∧
    ¬ signal ans (z (u+1)) ∧
    z (u+2) = ((if reset then q else ans b),0,inp n b)
end RC
end

section
namespace RC

private lemma speed {k : ℕ} {A : M k} {a b : Z k} (h : step A a = some b) :
    a.2.1 - 1 ≤ b.2.1 ∧ b.2.1 ≤ a.2.1 + 1 := by
  unfold step at h
  obtain ⟨⟨w,d,q⟩,_,rfl⟩ := Option.map_eq_some_iff.mp h
  cases d <;> simp
  omega

private def equalOff {k : ℕ} (s : ℤ) (a b : Z k) :=
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ ∀ i, i ≠ s → a.2.2 i = b.2.2 i

private lemma paired {k : ℕ} {A : M k} {a b c d : Z k} {s : ℤ}
    (ha : step A a = some c) (hb : step A b = some d) (h : equalOff s a b)
    (hx : a.2.1 ≠ s) : equalOff s c d := by
  obtain ⟨hq,hi,hf⟩ := h
  unfold step at ha hb
  obtain ⟨⟨w,r,q⟩,he,rfl⟩ := Option.map_eq_some_iff.mp ha
  rw [hf _ hx,hi,hq] at he
  rw [he,Option.map_some,Option.some.injEq] at hb
  subst d
  refine ⟨rfl,by simp [hi],fun i h => ?_⟩
  simp only [hi,hf _ h]

theorem lower : ∀ (k : ℕ) (M : M k) (q : Fin k) (ans : Bool → Fin k)
    (n : ℕ) (T : Bool → ℕ), Function.Injective ans →
    (∀ b, report k M q ans n b (T b) true) → ∀ b, 2*(n+2) ≤ T b := by
  intro k A q ans n T hi hr b
  by_contra! h
  obtain ⟨x,hx,h0,hf,ht,_⟩ := hr b
  obtain ⟨y,hy,h0',hf',ht',_⟩ := hr (!b)
  have hbound (a t : ℕ) (hat : a ≤ t) (htu : t ≤ T b) :
      (x t).2.1 - (x a).2.1 ≤ (t:ℤ)-a ∧ (x a).2.1 - (x t).2.1 ≤ (t:ℤ)-a := by
    induction t, hat using Nat.le_induction with
    | base => simp
    | succ i hai ih =>
      have := speed (hx i (by omega))
      specialize ih (by omega)
      omega
  have hn (t : ℕ) (htb : t ≤ T b) : (x t).2.1 ≠ (n:ℤ)+2 := by
    have h1 := hbound 0 t (by omega) htb
    have h2 := hbound t (T b) htb le_rfl
    rw [h0] at h1
    rw [ht] at h2
    dsimp only at h1 h2
    omega
  have hs (t : ℕ) (hb : t ≤ T b) (hb' : t ≤ T (!b)) :
      equalOff ((n:ℤ)+2) (x t) (y t) := by
    induction t with
    | zero =>
      rw [h0,h0']
      exact ⟨rfl,rfl,fun i hh => by simp [inp,hh]⟩
    | succ t ih =>
      exact paired (hx t (by omega)) (hy t (by omega))
        (ih (by omega) (by omega)) (hn _ (by omega))
  rcases lt_trichotomy (T b) (T (!b)) with hl|he|hg
  · obtain ⟨hq,hp,_⟩ := hs (T b) le_rfl hl.le
    rw [ht] at hq hp
    exact hf' _ hl ⟨hp.symm,b,hq.symm⟩
  · obtain ⟨hq,_⟩ := hs (T b) le_rfl he.le
    rw [ht,he,ht'] at hq
    have := hi hq
    cases b <;> contradiction
  · obtain ⟨hq,hp,_⟩ := hs (T (!b)) hg.le le_rfl
    rw [ht'] at hq hp
    exact hf _ hg ⟨hp,(!b),hq⟩
end RC
end

section
namespace RC
abbrev Q := Fin 9
def turn (b : Bool) : Q := if b then 4 else 3
def ans (b : Bool) : Q := if b then 6 else 5
def hop (b : Bool) : Q := if b then 8 else 7
def out (r b : Bool) : Q := if r then 0 else ans b
def line (r : Bool) (q : Q) (b : Bool) : Bool × Q :=
  if q = 0 then (true,1)
  else if q = 1 then (true,if b then 2 else 1)
  else if q = 2 then (false,turn b)
  else if q = 3 then (false,5)
  else if q = 4 then (false,6)
  else if q = 5 then (false,if b then 7 else 5)
  else if q = 6 then (false,if b then 8 else 6)
  else if q = 7 then (true,out r false)
  else (true,out r true)
def tm (r : Bool) : M 9 := fun q =>
  (some (false,line r q false),some (true,line r q true))
lemma go (r : Bool) (q q' : Q) (x y : ℤ) (f : ℤ → Bool) (d : Bool)
    (hq : line r q (f x) = (d,q')) (hy : x+(if d then 1 else -1)=y) :
    step (tm r) (q,x,f) = some (q',y,f) := by
  have same : (fun i => if i=x then f x else f i) = f := by funext i;split <;> grind
  cases h : f x <;> rw [h] at hq same <;> simp [step,tm,h,hq,hy] <;> funext i <;> by_cases e : i = x <;> simp [e,h]
set_option maxHeartbeats 1200000 in
theorem upper : ∀ r : Bool, ∃ (k : ℕ) (M : M k) (q : Fin k) (a : Bool → Fin k),
    k ≤ 10 ∧ Function.Injective a ∧ ∀ (n : ℕ) (b : Bool), report k M q a n b (2*(n+2)) r := by
  intro r
  refine ⟨9,tm r,0,ans,by decide,?_,?_⟩
  · intro a b h;cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  intro n b
  let z := fun t : ℕ => ((if t=0 then 0 else if t≤n+1 then 1 else if t=n+2 then 2 else
      if t=n+3 then turn b else if t≤2*(n+2) then ans b else
      if t=2*(n+2)+1 then hop b else out r b),
    (if t≤n+2 then (t:ℤ) else if t≤2*(n+2)+1 then 2*((n:ℤ)+2)-t else 0),inp n b)
  refine ⟨z,?_,by simp [z],?_,?_,?_,?_⟩
  · intro t ht
    have gr : t=0 ∨ (0<t ∧ t<n+1) ∨ t=n+1 ∨ t=n+2 ∨ t=n+3 ∨
        (n+3<t ∧ t<2*(n+2)) ∨ t=2*(n+2) ∨ t=2*(n+2)+1 := by omega
    rcases gr with h|h|h|h|h|h|h|h
    all_goals dsimp only [z];repeat' first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    · apply go _ _ _ _ _ _ true <;> rfl
    · apply go _ _ _ _ _ _ true
      · rw [show inp n b t = false by simp [inp];split <;> simp_all <;> omega];rfl
      · norm_num <;> omega
    · apply go _ _ _ _ _ _ true
      · rw [show inp n b t = true by simp [inp];split <;> simp_all <;> omega];rfl
      · norm_num <;> omega
    · apply go _ _ _ _ _ _ false
      · rw [show inp n b t = b by unfold inp;rw [ite_eq_left (by omega)]];rfl
      · norm_num <;> omega
    · apply go _ _ _ _ _ _ false
      · cases b <;> rfl
      · norm_num <;> omega
    · apply go _ _ _ _ _ _ false
      · rw [show inp n b (2*((n:ℤ)+2)-t) = false by unfold inp;rw [ite_eq_right (by omega)];simp;omega]
        cases b <;> rfl
      · norm_num <;> omega
    · apply go _ _ _ _ _ _ false
      · rw [show inp n b (2*((n:ℤ)+2)-t) = true by unfold inp;rw [ite_eq_right (by omega)];simp;omega]
        cases b <;> rfl
      · norm_num <;> omega
    · apply go _ _ _ _ _ _ true
      · cases b <;> rfl
      · norm_num <;> omega
  · intro t ht h
    obtain ⟨e,v,hv⟩ := h
    simp only [z] at e hv
    have : t=0 := by split_ifs at e <;> omega
    subst t; cases v <;> simp [ans] at hv
  · dsimp only [z];repeat' first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
    simp only [Prod.mk.injEq, true_and, and_true];omega
  · intro u;have h := u.1;dsimp only [z] at h;split_ifs at h <;> omega
  · change z (2*(n+2)+2) = (out r b,0,inp n b)
    dsimp only [z];repeat' first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)]
end RC
end

section
theorem Conjectures.Goldbach.TmRepeatedBitRecoveryCycle : (by
  exact
    let Config := fun k : ℕ => Fin k × (ℤ → Bool)
    let Move := fun k : ℕ => Bool × Bool × Fin k
    let Row := fun k : ℕ => Option (Move k) × Option (Move k)
    let Machine := fun k : ℕ => Fin k → Row k
    let inp := fun (n : ℕ) (b : Bool) (x : ℤ) =>
      if x = (n : ℤ)+2 then b else decide (x = 0 ∨ x = (n : ℤ)+1)
    let report := fun (k : ℕ) (M : Machine k) (q : Fin k) (ans : Bool → Fin k)
        (n : ℕ) (b : Bool) (u : ℕ) (reset : Bool) =>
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
      let signal := fun s : State => s.2.1 = 0 ∧ ∃ v, s.1 = ans v
      ∃ z : ℕ → State,
        (∀ t, t < u+2 → stepAt (z t) = some (z (t+1))) ∧
        z 0 = (q,0,inp n b) ∧
        (∀ t, t < u → ¬ signal (z t)) ∧
        z u = (ans b,0,inp n b) ∧
        ¬ signal (z (u+1)) ∧
        z (u+2) = ((if reset then q else ans b),0,inp n b)
    (∀ (k : ℕ) (M : Machine k) (q : Fin k) (ans : Bool → Fin k) (n : ℕ)
        (T : Bool → ℕ), Function.Injective ans →
        (∀ b, report k M q ans n b (T b) true) →
        ∀ b, 2*(n+2) ≤ T b) ∧
    (∀ reset : Bool, ∃ (k : ℕ) (M : Machine k) (q : Fin k) (ans : Bool → Fin k),
        k ≤ 10 ∧ Function.Injective ans ∧
        ∀ (n : ℕ) (b : Bool), report k M q ans n b (2*(n+2)) reset)) := by
  exact And.intro RC.lower RC.upper
end
