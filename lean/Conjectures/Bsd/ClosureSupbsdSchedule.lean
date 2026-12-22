import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Monotone.Basic

theorem Conjectures.Bsd.ClosureSupbsdSchedule : (by classical exact ∀ {Q : Type*} [Preorder Q] (D : Q → Type*), (∀ q, Countable (D q)) → ∀ (done : ∀ {q}, D q → Q → Prop), (∀ {q} (d : D q) (r : Q), ∃ r', r ≤ r' ∧ done d r') → ∀ (q₀ : Q), ∃ s : ℕ → Q, s 0 = q₀ ∧ Monotone s ∧ ∀ a (d : D (s a)), ∃ b, a ≤ b ∧ done d (s b)) := by
  classical
  intro Q _ D cnt done extend q₀
  let code (q : Q) : D q → ℕ := (cnt q).exists_injective_nat.choose
  have inj (q : Q) : Function.Injective (code q) := (cnt q).exists_injective_nat.choose_spec
  have next (q r : Q) (n : ℕ) :
      ∃ z, r ≤ z ∧ ∀ d : D q, code q d = n → done d z := by
    by_cases h : ∃ d : D q, code q d = n
    · obtain ⟨d, hd⟩ := h
      obtain ⟨z, hz, ht⟩ := extend d r
      refine ⟨z, hz, fun e he => ?_⟩
      rwa [inj q (he.trans hd.symm)]
    exact ⟨r, le_rfl, fun d hn => (h ⟨d, hn⟩).elim⟩
  let step (m : ℕ) (rec : ∀ t < m, Q) : Q :=
    match m with
    | 0 => q₀
    | n+1 => (next (rec (Nat.unpair n).1 (Nat.lt_succ_of_le (Nat.unpair_left_le n)))
        (rec n (Nat.lt_succ_self n)) (Nat.unpair n).2).choose
  let s : ℕ → Q := Nat.strongRec step
  have succ (n : ℕ) : s n ≤ s (n+1) ∧
      ∀ d : D (s (Nat.unpair n).1), code _ d = (Nat.unpair n).2 → done d (s (n+1)) := by
    have eq : s (n+1) = (next (s (Nat.unpair n).1) (s n) (Nat.unpair n).2).choose := by
      unfold s
      rw [Nat.strongRec_eq]
    rw [eq]
    exact (next _ _ _).choose_spec
  refine ⟨s, ?_, monotone_nat_of_le_succ fun n => (succ n).1, ?_⟩
  · unfold s
    rw [Nat.strongRec_eq]
  intro a d
  refine ⟨Nat.pair a (code _ d) + 1, (Nat.left_le_pair a _).trans (Nat.le_succ _), ?_⟩
  have hh := (succ (Nat.pair a (code _ d))).2
  rw [Nat.unpair_pair] at hh
  exact hh d rfl

