import Mathlib

theorem Conjectures.Goldbach.RoughSortedProfileEnumeration : (by
  classical
  exact ∀ P : ℕ → ℕ → ℕ → Finset (List ℕ),
    (∀ s z : ℕ, P 0 s z = if s = 0 then {[]} else ∅) →
    (∀ k s z : ℕ, P (k + 1) s z =
      (Finset.Icc z (s / (k + 1))).biUnion (fun a =>
        (P k (s - a) a).image (fun t => a :: t))) →
    ∀ (k s z : ℕ) (t : List ℕ),
      (t ∈ P k s z ↔ t.length = k ∧ t.sum = s ∧
        (∀ a ∈ t, z ≤ a) ∧ t.Pairwise (fun x y => x ≤ y))) := by
  classical
  intro P h0 hs k
  have aux (a : ℕ) (l : List ℕ) (h : ∀ b ∈ l, a ≤ b) : a * l.length ≤ l.sum := by
    induction l with
    | nil => simp
    | cons b t ih =>
      rw [List.length_cons, Nat.mul_succ, List.sum_cons, Nat.add_comm b]
      exact Nat.add_le_add (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))) (h b (by simp))
  induction k with
  | zero =>
    intro s z t
    rw [h0]
    cases s <;> cases t <;> simp
  | succ k ih =>
    intro s z t
    rw [hs, Finset.mem_biUnion]
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hz, hb⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hlen, hsum, hlo, hpair⟩ := (ih _ _ _).mp hl
      have htt : a ≤ s := hb.trans (Nat.div_le_self _ _)
      refine ⟨by simp [hlen], by simp only [List.sum_cons]; omega, ?_,
        List.pairwise_cons.mpr ⟨hlo, hpair⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hz
      · exact hz.trans (hlo x hx)
    · rintro ⟨hlen, hsum, hlo, hpair⟩
      cases t with
      | nil => simp at hlen
      | cons a l =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        rw [List.sum_cons] at hsum
        obtain ⟨ha, hp⟩ := List.pairwise_cons.mp hpair
        refine ⟨a, Finset.mem_Icc.mpr ⟨hlo a (by simp), ?_⟩,
          Finset.mem_image.mpr ⟨l, (ih _ _ _).mpr ⟨hlen, by omega, ha, hp⟩, rfl⟩⟩
        apply (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
        rw [Nat.mul_succ, ← hlen]
        have := aux a l ha
        omega
