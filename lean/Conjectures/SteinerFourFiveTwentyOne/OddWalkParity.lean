import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity

theorem Conjectures.SteinerFourFiveTwentyOne.OddWalkParity : (by
    classical
    exact
      ∀ L : Finset (Finset (Fin 21)), (∀ Q ∈ L, Q.card = 4) →
      (∀ U : Finset (Fin 21), U.card = 3 → (L.filter (fun Q => U ⊆ Q)).card ≤ 2) →
      (∃ n : ℕ, ∃ q : Fin (2 * n + 3) → Finset (Fin 21),
        (∀ i, q i ∈ L) ∧ (∀ i, (q i ∩ q (i + 1)).card = 3)) →
      ∃ S : Finset (Finset (Fin 21)), Odd S.card ∧
        (∀ U ∈ S, U.card = 3 ∧ (L.filter (fun Q => U ⊆ Q)).card = 2) ∧
        (∀ Q ∈ L, Even (S.filter (fun U => U ⊆ Q)).card)) := by
  classical
  intro L h4 h2 h
  obtain ⟨n, q, hq, h3⟩ := h
  let e := fun i : Fin (2 * n + 3) => q i ∩ q (i + 1)
  have neq : ∀ i, q i ≠ q (i+1) := by
    intro i hi
    have ht := h3 i
    rw [hi, Finset.inter_self, h4 _ (hq _)] at ht
    contradiction
  have edge : ∀ i, L.filter (fun Q => e i ⊆ Q) = {q i, q (i + 1)} := by
    intro i
    symm
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_filter.mpr ⟨hq _, Finset.inter_subset_left⟩,
        Finset.mem_filter.mpr ⟨hq _, Finset.inter_subset_right⟩⟩
    · rw [Finset.card_pair (neq i)]
      exact h2 _ (h3 i)
  let T := Finset.univ.image e
  let w := fun U : Finset (Fin 21) => ∑ i, if e i = U then (1 : ZMod 2) else 0
  let S := T.filter (fun U => w U = 1)
  have count (f : Finset (Fin 21) → ZMod 2) :
      ∑ U ∈ S, f U = ∑ i, f (e i) := by
    change (∑ U ∈ T.filter _, f U) = _
    rw [Finset.sum_filter]
    calc
      _ = ∑ U ∈ T, w U * f U := by
        apply Finset.sum_congr rfl
        intro U _
        have hw : w U = 0 ∨ w U = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) _
        rcases hw with hw|hw <;> simp [hw]
      _ = _ := by
        simp only [w, Finset.sum_mul, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_ite_eq]
        exact ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨S, ?_, ?_, ?_⟩
  · have ht := count (fun _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin] at ht
    have hv := congrArg ZMod.val ht
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    rw [Nat.odd_iff]
    omega
  · intro U hU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hU).1
    exact ⟨h3 i, by rw [edge, Finset.card_pair (neq i)]⟩
  · intro Q hQ
    let g := fun i => if Q = q i then (1 : ZMod 2) else 0
    have hcard : ((S.filter fun U => U ⊆ Q).card : ZMod 2) = 0 := by
      rw [← Finset.sum_boole, count]
      calc
        _ = ∑ i, (g i + g (i + 1)) := by
          apply Finset.sum_congr rfl
          intro i _
          have he : e i ⊆ Q ↔ Q = q i ∨ Q = q (i+1) := by
            have hh := congrArg (fun B : Finset (Finset (Fin 21)) => Q ∈ B) (edge i)
            simpa [hQ] using (Iff.of_eq hh)
          simp only [he]
          by_cases hq' : Q = q i
          ·
            simp [g, hq', neq i]
          · simp [g, hq']
        _ = 0 := by
          rw [Finset.sum_add_distrib, show (∑ i, g (i+1)) = ∑ i, g i from
            Equiv.sum_comp (Equiv.addRight 1) g]
          exact (by decide : ∀ x : ZMod 2, x + x = 0) _
    have hv := congrArg ZMod.val hcard
    rw [ZMod.val_natCast, ZMod.val_zero] at hv
    exact Nat.even_iff.mpr hv
