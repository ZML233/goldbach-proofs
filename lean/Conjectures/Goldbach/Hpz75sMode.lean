import Mathlib

theorem Conjectures.Goldbach.Hpz75sMode : (by
  classical
  exact
    ∀ (G U : Type) [AddCommGroup G] [Fintype G] [AddCommGroup U]
        (c : G → G → U) (t : G → U),
      (∀ x y z, c x y + c (x+y) z = c y z + c x (y+z)) →
      let N := Fintype.card G
      let E := (Finset.univ.filter fun p : G × G => t p.1 + t p.2 - t (p.1+p.2) ≠ c p.1 p.2).card
      9*E < 2*N^2 →
        ∀ x, ∃! u : U, 2*N < 3*(Finset.univ.filter fun y => c x y + t (x+y) - t y = u).card) := by
  classical
  intro G U _ _ _ c t hcoc N E hE x
  let v : G → U := fun y => c x y + t (x+y) - t y
  show ∃! u : U, 2*N < 3*(Finset.univ.filter fun y => v y = u).card
  have key : ∀ y z, t y + t z - t (y+z) = c y z → t (x+y) + t z - t (x+y+z) = c (x+y) z →
      v (y+z) = v y := by
    intro y z h1 h2
    simp only [v]
    have h3 : c x (y+z) = c x y + c (x+y) z - c y z := by rw [hcoc x y z]; abel
    rw [h3, ← h1, ← h2, ← add_assoc x y z]; abel
  let Bd : G × G → Prop := fun p => t p.1 + t p.2 - t (p.1+p.2) ≠ c p.1 p.2
  have hE' : E = (Finset.univ.filter Bd).card := rfl
  let Agree := (Finset.univ : Finset (G×G)).filter (fun p => v p.2 = v p.1)
  let Good := (Finset.univ : Finset (G×G)).filter (fun p => ¬ Bd p ∧ ¬ Bd (x + p.1, p.2))
  have hGA : Good.card ≤ Agree.card := by
    apply Finset.card_le_card_of_injOn (fun p => (p.1, p.1 + p.2))
    · intro p hp
      simp only [Good, Agree, Bd, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp ⊢
      exact key p.1 p.2 hp.1 hp.2
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      have h2 := h.2
      rw [h.1] at h2
      exact Prod.ext h.1 (add_left_cancel h2)
  have hGc : N*N ≤ Good.card + 2*E := by
    have h1 : (Finset.univ : Finset (G×G)).card = N*N := by
      simp [N, Finset.card_univ, Fintype.card_prod]
    have hsh : (Finset.univ.filter fun p : G × G => Bd (x+p.1, p.2)).card = E := by
      rw [hE']
      apply Finset.card_bij (fun p _ => (x+p.1, p.2))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (add_left_cancel h.1) h.2
      · intro q hq
        refine ⟨(q.1 - x, q.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          simpa using hq
        · simp
    have h2 : (Finset.univ.filter fun p : G×G => ¬ (¬ Bd p ∧ ¬ Bd (x + p.1, p.2))).card ≤ 2*E := by
      calc _ ≤ ((Finset.univ.filter Bd) ∪ (Finset.univ.filter fun p : G × G => Bd (x+p.1, p.2))).card := by
            apply Finset.card_le_card
            intro p
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            tauto
        _ ≤ (Finset.univ.filter Bd).card + (Finset.univ.filter fun p : G × G => Bd (x+p.1, p.2)).card :=
            Finset.card_union_le _ _
        _ = 2*E := by rw [hsh, ← hE']; ring
    have h3 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (G×G))) (fun p : G × G => ¬ Bd p ∧ ¬ Bd (x + p.1, p.2))
    simp only [Good] at *
    omega
  let n : G → ℕ := fun y => (Finset.univ.filter fun w => v w = v y).card
  have hAg : Agree.card = ∑ y, n y := by
    simp only [Agree, n, Finset.card_filter]
    rw [Fintype.sum_prod_type]
  obtain ⟨y0, hy0⟩ := Finite.exists_max n
  let C := Finset.univ.filter fun y => v y = v y0
  have hCa : C.card = n y0 := rfl
  have hNcard : ∀ y, v y ≠ v y0 → n y + n y0 ≤ N := by
    intro y hy
    rw [← hCa]
    simp only [n]
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_univ _
    · rw [Finset.disjoint_filter]
      intro w _ h1 h2
      exact hy (h1.symm.trans h2)
  have hbig : 2*N < 3 * n y0 := by
    by_contra hcon
    push Not at hcon
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G) (fun y => v y = v y0) n
    have hC : ∑ y ∈ C, n y = n y0 * n y0 := by
      rw [Finset.sum_congr rfl (g := fun _ => n y0)]
      · rw [Finset.sum_const, smul_eq_mul, hCa]
      · intro y hy
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [n, hy]
    let D := Finset.univ.filter fun y => ¬ v y = v y0
    have hDcard : D.card + n y0 = N := by
      rw [← hCa, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hK1 : ∑ y ∈ D, n y ≤ D.card * n y0 := by
      rw [← smul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro y _; exact hy0 y
    have hK2 : ∑ y ∈ D, n y ≤ D.card * D.card := by
      rw [← smul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro y hy
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have := hNcard y hy
      omega
    have hS : Agree.card = n y0 * n y0 + ∑ y ∈ D, n y := by
      rw [hAg, ← hsplit, ← hC]
    have hE2 : 9*E < 2*N^2 := hE
    set a := n y0
    set b := D.card
    set K := ∑ y ∈ D, n y
    have hS2 : N*N ≤ a*a + K + 2*E := by omega
    rw [← hDcard] at hE2 hS2 hcon
    clear_value a b K
    zify at *
    rcases le_or_gt (2*a) (b+a) with h | h
    · nlinarith
    · nlinarith [mul_nonneg (show (0:ℤ) ≤ 2*a - b by linarith) (show (0:ℤ) ≤ 2*b - a by linarith)]
  refine ⟨v y0, hbig, ?_⟩
  intro u hu
  by_contra hne
  have hdis : Disjoint (Finset.univ.filter fun y => v y = u) (Finset.univ.filter fun y => v y = v y0) := by
    rw [Finset.disjoint_filter]
    intro w _ h1 h2
    exact hne (h1.symm.trans h2)
  have := Finset.card_union_of_disjoint hdis
  have h2 := Finset.card_le_univ ((Finset.univ.filter fun y => v y = u) ∪ (Finset.univ.filter fun y => v y = v y0))
  change 2*N < 3*n y0 at hbig
  simp only [n] at hbig
  have hN : Fintype.card G = N := rfl
  omega
