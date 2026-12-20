import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
open scoped BigOperators

private theorem sum_one (s : Finset ℕ) : (∑ _ ∈ s, (1 : ℕ)) = s.card := by simp

theorem Conjectures.Goldbach.Hpj18sColumnBudget : by
  classical
  exact
    ∀ (A : Finset ℕ) (L H p : ℕ), 0 < L → L ≤ H → Nat.Prime p → 2 < p →
    (∀ a ∈ A, Odd a ∧ a < 2*L) →

    let C := fun (n p : ℕ) => (A.filter (fun a =>
      p ∣ (n-a) ∧ p^2 ≤ n-a ∧ Nat.Prime ((n-a)/p))).card

    let F := fun b : ℕ => ((Finset.Icc p b).filter Nat.Prime).card
    (∑ t ∈ Finset.Icc L H, C (2*t) p) =
      ∑ a ∈ A, (F ((2*H-a)/p) - F ((2*L-a-1)/p))
:= by
  intro A L H p hL hLH hp hp2 hA
  dsimp only
  conv_lhs => simp only [← sum_one, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have hpos := hp.pos
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨hao, hal⟩ := hA a ha
  let b := (2*H-a)/p
  let c := (2*L-a-1)/p
  let B := (Finset.Icc p b).filter Nat.Prime
  let C := (Finset.Icc p c).filter Nat.Prime
  have hCB : C ⊆ B := by
    intro q hq
    change q ∈ (Finset.Icc p c).filter Nat.Prime at hq
    change q ∈ (Finset.Icc p b).filter Nat.Prime
    simp only [Finset.mem_filter, Finset.mem_Icc] at *
    have hcb : c ≤ b := Nat.div_le_div_right (by omega)
    exact ⟨⟨hq.1.1, hq.1.2.trans hcb⟩, hq.2⟩
  change _ = B.card - C.card
  rw [← Finset.inter_eq_left.mpr hCB, ← Finset.card_sdiff]
  rw [← Finset.sum_filter, sum_one]
  apply Finset.card_bij (fun t _ => (2*t-a)/p)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht
    obtain ⟨⟨htL, htH⟩, hd, hsq, hq⟩ := ht
    have he := Nat.div_mul_cancel hd
    have hqp : p ≤ (2*t-a)/p := by
      apply (Nat.le_div_iff_mul_le hpos).2
      simpa [pow_two] using hsq
    have hqb : (2*t-a)/p ≤ b := Nat.div_le_div_right (by omega)
    have hqc : c < (2*t-a)/p := (Nat.div_lt_iff_lt_mul hpos).2 (by rw [he]; omega)
    change _ ∈ B \ C
    simp only [B, C, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨hqp,hqb⟩, hq⟩, fun h => (not_le_of_gt hqc) h.1.2⟩
  · intro t ht u hu e
    simp only [Finset.mem_filter, Finset.mem_Icc] at ht hu
    have ht' := Nat.div_mul_cancel ht.2.1
    have hu' := Nat.div_mul_cancel hu.2.1
    rw [e, hu'] at ht'
    omega
  · intro q hq
    change q ∈ B \ C at hq
    simp only [B, C, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨hqp,hqb⟩,hqprime⟩,hnq⟩ := hq
    have hqc : c < q := lt_of_not_ge fun h => hnq ⟨⟨hqp,h⟩,hqprime⟩
    have hlo := (Nat.div_lt_iff_lt_mul hpos).1 hqc
    have hhi := (Nat.le_div_iff_mul_le hpos).1 hqb
    have he := Nat.div_mul_cancel (((hqprime.odd_of_ne_two (by omega)).mul hodd).add_odd hao).two_dvd
    let t := (q*p+a)/2
    have he' : 2*t = q*p+a := by dsimp [t]; omega
    have hdt : 2*t-a = q*p := by omega
    have het : (2*t-a)/p = q := by rw [hdt, Nat.mul_div_cancel _ hpos]
    have htL : L ≤ t := by omega
    have htH : t ≤ H := by omega
    refine ⟨t, ?_, het⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨htL,htH⟩, ?_, ?_, het.symm ▸ hqprime⟩
    · rw [hdt, Nat.mul_comm]; exact dvd_mul_right _ _
    · rw [hdt, pow_two]; exact Nat.mul_le_mul_right p hqp
