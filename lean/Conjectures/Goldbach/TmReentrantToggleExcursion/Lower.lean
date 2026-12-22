import Conjectures.Goldbach.TmReentrantToggleExcursion.Sweep
namespace SweepTape
variable {k r : ℕ}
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


def data (r l : ℕ) (a b : Bool) (x : ℤ) :=
  if x = (r : ℤ) then b else if x = (l : ℤ) then a else false

theorem lower (M : Machine k) (q : Fin k) {l T : ℕ} (hl : l < r)
    (z : Bool → ℕ → State k)
    (h : ∀ b t, t < T → step M (z b t) = some (z b (t+1)))
    (h0 : ∀ b, z b 0 = (q,0,data r l false b))
    (he : ∀ b, z b T = (q,0,data r l (Bool.xor false b) b)) :
    2*r ≤ T := by
  apply Nat.le_of_not_lt
  intro hT
  let b := false
  have move (t : ℕ) (ht : t < T) :
      (z b (t+1)).2.1 = (z b t).2.1 + 1 ∨ (z b (t+1)).2.1 = (z b t).2.1 - 1 := by
    obtain ⟨_,s,_,e,_⟩ := action (h b t ht)
    cases s <;> simp at e <;> omega
  have fw (t : ℕ) (ht : t ≤ T) : (z b t).2.1 ≤ t := by
    induction t with
    | zero => simp [h0]
    | succ t ih => specialize ih (by omega); have := move t ht; omega
  have bw (t : ℕ) (ht : t ≤ T) : (z b t).2.1 ≤ (T : ℤ) - t := by
    induction ht using Nat.decreasingInduction with
    | self => simp [he]
    | of_succ t ht ih => have := move t ht; omega
  have bad : False := by
    let c := !b
    have sync (t : ℕ) (ht : t ≤ T) :
        (z b t).1 = (z c t).1 ∧ (z b t).2.1 = (z c t).2.1 ∧
        ∀ i, i ≠ (r : ℤ) → (z b t).2.2 i = (z c t).2.2 i := by
      induction t with
      | zero =>
        rw [h0,h0]
        exact ⟨rfl,rfl,fun i hne => by simp [data,hne]⟩
      | succ t ih =>
        obtain ⟨a,d,F⟩ := ih (by omega)
        have ne : (z b t).2.1 ≠ (r : ℤ) := by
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
    have e := (sync (T) le_rfl).2.2 (l : ℤ) (by omega)
    rw [he,he] at e
    simp [data,c,b,show (l:ℤ)≠r by omega] at e
  exact bad
end SweepTape
