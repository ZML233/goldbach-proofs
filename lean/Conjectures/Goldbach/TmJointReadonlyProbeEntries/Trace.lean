import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.SplitIfs

namespace EntryRead

abbrev State (k : ℕ) := Fin k × ℤ × (ℤ → Bool)
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Machine (k : ℕ) := Fin k → Option (Move k) × Option (Move k)
variable {k r : ℕ} {ro : Bool}

def read (M : Machine k) (s : Fin k) (v : Bool) := if v then (M s).2 else (M s).1

def step (M : Machine k) (c : State k) : Option (State k) :=
  (read M c.1 (c.2.2 c.2.1)).map fun (w,d,q) =>
    (q,c.2.1 + (if d then 1 else -1),fun i => if i = c.2.1 then w else c.2.2 i)

def f (r : ℕ) (b : Bool) := fun x : ℤ => if x = (r : ℤ) then b else false

def Shared {n : ℕ} (r : Fin n → ℕ) (k : ℕ) :=
  ∃ (M : Machine k) (entry : Fin n → Fin k) (a : Bool → Fin k), Function.Injective a ∧
    ∀ i b, ∃ z : ℕ → State k,
      ((∀ t, t < 2*r i → step M (z t) = some (z (t+1))) ∧ step M (z (2*r i)) = none) ∧
      z 0 = (entry i,0,f (r i) b) ∧ z (2*r i) = (a b,0,f (r i) b) ∧
        ∀ t, t ≤ 2*r i → (z t).2.2 = f (r i) b

abbrev Code {n : ℕ} (r : Fin n → ℕ) (R : ℕ) :=
  (Σ i, Fin (r i)) ⊕ (Fin (R+1) ⊕ Fin R)

theorem card {n : ℕ} (r : Fin n → ℕ) (R : ℕ) :
    Fintype.card (Code r R) = (List.ofFn r).sum + 2*R + 1 := by
  simp [Code,Fintype.card_sigma,List.sum_ofFn]
  <;> omega

theorem action {M : Machine k} {c d : State k} (e : step M c = some d) :
    ∃ v s, read M c.1 (c.2.2 c.2.1) = some (v,s,d.1) ∧
      d.2.1 = c.2.1 + (if s then 1 else -1) ∧
      ∀ i, i ≠ c.2.1 → d.2.2 i = c.2.2 i := by
  unfold step at e
  cases h : read M c.1 (c.2.2 c.2.1) with
  | none => rw [h] at e; contradiction
  | some p =>
    rcases p with ⟨v,s,j⟩
    rw [h] at e
    rw [← Option.some.inj e]
    exact ⟨v,s,rfl,rfl,fun i hi => if_neg hi⟩

theorem reach (M : Machine k) (q : Fin k) (a : Bool → Fin k) (ha : Function.Injective a)
    (z : Bool → ℕ → State k)
    (h : ∀ b t, t < 2*r → step M (z b t) = some (z b (t+1)))
    (h0 : ∀ b, z b 0 = (q,0,f r b)) (he : ∀ b, z b (2*r) = (a b,0,f r b)) :
    ∀ b t, t ≤ 2*r → (z b t).2.1 = if t ≤ r then (t : ℤ) else (2*r : ℤ)-t := by
  intro b
  have move (t : ℕ) (ht : t < 2*r) :
      (z b (t+1)).2.1 = (z b t).2.1 + 1 ∨ (z b (t+1)).2.1 = (z b t).2.1 - 1 := by
    obtain ⟨_,s,_,e,_⟩ := action (h b t ht)
    cases s <;> simp at e <;> omega
  have fw (t : ℕ) (ht : t ≤ 2*r) : (z b t).2.1 ≤ t := by
    induction t with
    | zero => simp [h0]
    | succ t ih => specialize ih (by omega); have := move t ht; omega
  have bw (t : ℕ) (ht : t ≤ 2*r) : (z b t).2.1 ≤ (2*r : ℤ) - t := by
    induction ht using Nat.decreasingInduction with
    | self => simp [he]
    | of_succ t ht ih => have := move t ht; omega
  have mid : (z b r).2.1 = r := by
    apply Classical.byContradiction
    intro hm
    let c := !b
    have sync (t : ℕ) (ht : t ≤ 2*r) :
        (z b t).1 = (z c t).1 ∧ (z b t).2.1 = (z c t).2.1 ∧
        ∀ i, i ≠ (r : ℤ) → (z b t).2.2 i = (z c t).2.2 i := by
      induction t with
      | zero =>
        rw [h0,h0]
        exact ⟨rfl,rfl,fun i hne => by simp [f,hne]⟩
      | succ t ih =>
        obtain ⟨a,d,F⟩ := ih (by omega)
        have ne : (z b t).2.1 ≠ (r : ℤ) := by
          by_cases ht' : t = r
          · exact ht'.symm ▸ hm
          have := fw t (by omega); have := bw t (by omega); omega
        have g := F (z b t).2.1 ne
        have e := h b t ht
        have j := h c t ht
        unfold step at e j
        rw [g,a,d] at e
        cases hr : read M (z c t).1 ((z c t).2.2 (z c t).2.1) with
        | none => rw [hr] at e; contradiction
        | some p =>
          rcases p with ⟨v,l,p⟩
          rw [hr] at e j
          rw [← Option.some.inj e,← Option.some.inj j]
          exact ⟨rfl,rfl,fun i hne => by simp [F i hne]⟩
    have e := (sync (2*r) le_rfl).1
    rw [he,he] at e
    have := ha e
    cases b <;> simp [c] at this
  have left (t : ℕ) (ht : t ≤ r) : (z b t).2.1 = (t : ℤ) := by
    induction ht using Nat.decreasingInduction with
    | self => exact mid
    | of_succ t ht ih => have := move t (by omega); have := fw t (by omega); omega
  have right (t : ℕ) (ht : r ≤ t) (hh : t ≤ 2*r) : (z b t).2.1 = (2*r : ℤ)-t := by
    induction t,ht using Nat.le_induction with
    | base => omega
    | succ t ht ih =>
      specialize ih (by omega); have := move t hh; have := bw (t+1) hh; omega
  intro t ht
  split
  · exact left t (by omega)
  · exact right t (by omega) ht

end EntryRead
