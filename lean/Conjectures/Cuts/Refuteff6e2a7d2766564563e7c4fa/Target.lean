import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Core

namespace GN06

variable {n x b c : ℕ} {inc : Bool}

/-- Fixed-direction version of the path quantified in the frozen problem. -/
def Path (n : ℕ) (inc : Bool) (b x : ℕ) : Prop :=
  ∃ t ≤ b, ∃ f : ℕ → ℕ, f 0 = x ∧ Good n (f t) ∧
    (∀ j < t, ∃ i < 8, f (j+1) = jump n (f j) i) ∧
    ∀ j < t, Toward inc (f j) (f (j+1))

theorem Good.can (hg : Good n x) (b : ℕ) (inc : Bool) : Can n inc b x := by
  cases b with
  | zero => exact hg
  | succ b => exact Or.inl hg

theorem Can.mono (hc : Can n inc b x) (h : b ≤ c) : Can n inc c x := by
  induction b generalizing x c with
  | zero => exact Good.can hc c inc
  | succ b ih =>
    cases c with
    | zero => omega
    | succ c =>
      rw [Can] at hc ⊢
      rcases hc with hg | ⟨i, hi, ht, hp⟩
      · exact Or.inl hg
      · exact Or.inr ⟨i, hi, ht, ih hp (by omega)⟩

theorem Can.path (hc : Can n inc b x) : Path n inc b x := by
  have zeroPath (x b : ℕ) (hg : Good n x) : Path n inc b x :=
    ⟨0, Nat.zero_le b, fun _ => x, rfl, hg, by simp, by simp⟩
  induction b generalizing x with
  | zero => exact zeroPath _ _ hc
  | succ b ih =>
    rw [Can] at hc
    rcases hc with hg | ⟨i, hi, ht, hc⟩
    · exact zeroPath _ _ hg
    obtain ⟨t, hb, f, hf, hg, hm, hd⟩ := ih hc
    let g : ℕ → ℕ := fun j => Nat.casesOn j x f
    refine ⟨t+1, by omega, g, rfl, hg, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact ⟨i, hi, hf⟩
      | succ j => exact hm j (by omega)
    · intro j hj
      cases j with
      | zero =>
        change Toward inc x (f 0)
        rwa [hf]
      | succ j => exact hd j (by omega)

theorem Path.can (hp : Path n inc b x) : Can n inc b x := by
  induction b generalizing x with
  | zero =>
    obtain ⟨t, hb, f, hf, hg, _, _⟩ := hp
    rw [show t = 0 by omega, hf] at hg
    exact hg
  | succ b ih =>
    rw [Can]
    obtain ⟨t, hb, f, hf, hg, hm, hd⟩ := hp
    cases t with
    | zero => exact Or.inl (hf ▸ hg)
    | succ t =>
      obtain ⟨i, hi, hj⟩ := hm 0 (by omega)
      subst x
      refine Or.inr ⟨i, hi, ?_, ih ?_⟩
      · rw [← hj]
        exact hd 0 (by omega)
      · exact ⟨t, by omega, fun j => f (j+1), hj, hg,
          fun j hj' => hm (j+1) (by omega), fun j hj' => hd (j+1) (by omega)⟩

theorem can_iff_path : Can n inc b x ↔ Path n inc b x := ⟨Can.path, Path.can⟩

theorem mem_iff_valid :
    x ∈ (Finset.Icc 3 (n-3)).filter Odd ↔ Valid n x := by
  simp [Valid, Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff, and_assoc]

theorem frozen_iff : Frozen ↔ ∀ n : ℕ, 16384 ≤ n → Even n → Works n (Nat.log 2 n) := by
  simp only [Frozen, mem_iff_valid, Works, can_iff_path, Path, Toward,
    Bool.false_eq_true, ite_true, ite_false, Good, jump]
  constructor
  · intro h n hn he x hx
    obtain ⟨t, hb, f, hf, hg, hm, hd | hd⟩ := h n hn he x hx
    · exact .inl ⟨t, hb, f, hf, hg, hm, hd⟩
    · exact .inr ⟨t, hb, f, hf, hg, hm, hd⟩
  · intro h n hn he x hx
    rcases h n hn he x hx with ⟨t, hb, f, hf, hg, hm, hd⟩ | ⟨t, hb, f, hf, hg, hm, hd⟩
    · exact ⟨t, hb, f, hf, hg, hm, .inl hd⟩
    · exact ⟨t, hb, f, hf, hg, hm, .inr hd⟩

theorem refute (hn : 16384 ≤ n) (he : Even n) (hx : Valid n x)
    (hi : ¬Can n true (Nat.log 2 n) x) (hd : ¬Can n false (Nat.log 2 n) x) : ¬Frozen :=
  fun h => (frozen_iff.mp h n hn he x hx).elim hi hd

end GN06
