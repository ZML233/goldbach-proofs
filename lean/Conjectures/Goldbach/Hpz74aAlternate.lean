import Mathlib

private lemma sum_cross {G : Type} [AddCommGroup G] [DecidableEq G] (A B C : Finset G) (x : G) :
    (∑ a ∈ A, ((C ×ˢ B).filter (fun z : G × G => z.1 + z.2 = x - a)).card)
      = ∑ c ∈ C, ((A ×ˢ B).filter (fun z : G × G => z.1 + z.2 = x - c)).card := by
  simp_rw [Finset.card_filter]
  simp_rw [Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have hiff : (c + b = x - a) ↔ (a + b = x - c) := by
    constructor
    · intro h
      rw [eq_sub_iff_add_eq]
      have h2 : x = (c + b) + a := by
        calc
          x = (x - a) + a := by abel
          _ = (c + b) + a := by rw [h]
      rw [h2]
      abel
    · intro h
      rw [eq_comm, sub_eq_iff_eq_add]
      have h2 : x = (a + b) + c := by
        calc
          x = (x - c) + c := by abel
          _ = (a + b) + c := by rw [h]
      rw [h2]
      abel
  by_cases hcond : c + b = x - a
  · simp [hcond, hiff.mp hcond]
  · have h2 : ¬ (a + b = x - c) := mt hiff.mpr hcond
    simp [hcond, h2]

private lemma sum_R_eq {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (S B : Finset G) :
    (∑ x : G, ((S ×ˢ B).filter (fun z : G × G => z.1 + z.2 = x)).card) = S.card * B.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp [Finset.card_product]

private lemma sum_rhs {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (h : G) (q : ℕ) (hh : h ≠ 0) :
    (∑ x : G, (q + if x = 0 ∨ x = h then (1 : ℕ) else 0)) = q * Fintype.card G + 2 := by
  have hsplit : ∀ x : G, (if x = 0 ∨ x = h then (1 : ℕ) else 0) = (if x = 0 then 1 else 0) + (if x = h then 1 else 0) := by
    intro x
    by_cases hx0 : x = 0
    · subst x
      by_cases hxh : (0 : G) = h
      · exact absurd hxh.symm hh
      · simp [hxh]
    · by_cases hxh : x = h
      · subst x
        simp [hx0]
      · simp [hx0, hxh]
  rw [Finset.sum_add_distrib]
  simp only [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [Finset.sum_const, Finset.card_univ, mul_comm]

private lemma sum_R_shift {G : Type} [AddCommGroup G] [DecidableEq G]
    (S T B : Finset G) (h : G) (q : ℕ) (hh : h ≠ 0)
    (hR : ∀ y : G, ((T ×ˢ B).filter (fun z : G × G => z.1 + z.2 = y)).card
      = q + if y = 0 ∨ y = h then 1 else 0)
    (x : G) :
    (∑ s ∈ S, ((T ×ˢ B).filter (fun z : G × G => z.1 + z.2 = x - s)).card)
      = q * S.card + (if x ∈ S then 1 else 0) + (if x - h ∈ S then 1 else 0) := by
  have hsplit : ∀ s : G, (if x - s = 0 ∨ x - s = h then (1 : ℕ) else 0)
      = (if s = x then 1 else 0) + (if s = x - h then 1 else 0) := by
    intro s
    by_cases h1 : s = x
    · subst s
      by_cases h2 : x = x - h
      · exfalso
        apply hh
        calc h = x - (x - h) := by abel
          _ = x - x := by rw [← h2]
          _ = 0 := by abel
      · simp [h2]
    · by_cases h2 : s = x - h
      · subst s
        rw [show x - (x - h) = h by abel]
        simp [hh, h1]
      · have hc0 : x - s ≠ 0 := by
          intro hc
          apply h1
          calc s = x - (x - s) := by abel
            _ = x - 0 := by rw [hc]
            _ = x := by abel
        have hch : x - s ≠ h := by
          intro hc
          apply h2
          calc s = x - (x - s) := by abel
            _ = x - h := by rw [hc]
        simp [h1, h2, hc0, hch]
  calc
    (∑ s ∈ S, ((T ×ˢ B).filter (fun z : G × G => z.1 + z.2 = x - s)).card)
        = ∑ s ∈ S, (q + (if x - s = 0 ∨ x - s = h then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro s hs
          rw [hR]
    _ = ∑ s ∈ S, (q + ((if s = x then 1 else 0) + (if s = x - h then 1 else 0))) := by
          apply Finset.sum_congr rfl
          intro s hs
          rw [hsplit s]
    _ = q * S.card + (if x ∈ S then 1 else 0) + (if x - h ∈ S then 1 else 0) := by
          simp [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', mul_comm, add_assoc]

theorem Conjectures.Goldbach.Hpz74aAlternate : (by
  classical
  exact
    ∀ (G : Type) [AddCommGroup G] [Fintype G] (A B : Finset G) (h : G) (q : ℕ),
      h ≠ 0 →
      let R := fun (S : Finset G) (x : G) => ((S ×ˢ B).filter fun z => z.1 + z.2 = x).card
      (∀ x, R A x = q + if x = 0 ∨ x = h then 1 else 0) →
      ∀ C : Finset G, (∀ x, R C x = R A x) →
        ∀ x : G, (if x ∈ A then 1 else 0 : ℕ) + (if x+h ∈ A then 1 else 0) =
          (if x ∈ C then 1 else 0 : ℕ) + (if x+h ∈ C then 1 else 0)) := by
  classical
  intro G _ _ A B h q hh
  dsimp only
  intro hRA C hRC x
  have hRC' : ∀ y : G, ((C ×ˢ B).filter (fun z : G × G => z.1 + z.2 = y)).card
      = q + if y = 0 ∨ y = h then 1 else 0 := by
    intro y
    rw [hRC y, hRA y]
  have hA_tot : A.card * B.card = q * Fintype.card G + 2 := by
    rw [← sum_R_eq A B]
    calc
      (∑ y : G, ((A ×ˢ B).filter (fun z : G × G => z.1 + z.2 = y)).card)
          = ∑ y : G, (q + if y = 0 ∨ y = h then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro y hy
            exact hRA y
      _ = q * Fintype.card G + 2 := sum_rhs h q hh
  have hC_tot : C.card * B.card = q * Fintype.card G + 2 := by
    rw [← sum_R_eq C B]
    calc
      (∑ y : G, ((C ×ˢ B).filter (fun z : G × G => z.1 + z.2 = y)).card)
          = ∑ y : G, (q + if y = 0 ∨ y = h then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro y hy
            exact hRC' y
      _ = q * Fintype.card G + 2 := sum_rhs h q hh
  have hBpos : 0 < B.card := by
    by_contra hB
    have hBzero : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hB)
    have h0 := hRA 0
    rw [hBzero] at h0
    simp at h0
  have hAC : A.card = C.card := Nat.mul_right_cancel hBpos (hA_tot.trans hC_tot.symm)
  have hcross := sum_cross A B C (x + h)
  have hleft := sum_R_shift A C B h q hh hRC' (x + h)
  have hright := sum_R_shift C A B h q hh hRA (x + h)
  have hEq : q * A.card + (if x + h ∈ A then 1 else 0) + (if (x + h) - h ∈ A then 1 else 0)
      = q * C.card + (if x + h ∈ C then 1 else 0) + (if (x + h) - h ∈ C then 1 else 0) := by
    rw [← hleft, ← hright]
    exact hcross
  have hsub : (x + h) - h = x := by abel
  rw [hsub] at hEq
  rw [hAC] at hEq
  omega
