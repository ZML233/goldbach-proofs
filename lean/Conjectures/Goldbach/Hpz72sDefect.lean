import Mathlib

theorem Conjectures.Goldbach.Hpz72sDefect : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (A B : Finset (ZMod p)) (f : ZMod p → ℤ),
      A.Nonempty → B.Nonempty → A.card < p → B.card < p → (∑ x, f x) = 0 →
      let Y := fun (c j : ZMod p) => ∑ i ∈ A, f (c * (j+i))
      let T := fun c => ∑ j ∈ B, Y c j
      let D := fun (c : ZMod p) (S : Finset (ZMod p)) => ∑ j ∈ S, ∑ k ∈ S, (Y c j - Y c k)^2
      let b := (B.card : ℤ)
      let d := ((Bᶜ).card : ℤ)
      (∑ c ∈ (Finset.univ.erase (0 : ZMod p)),
        ((2:ℤ)*p*(T c)^2 + d*D c B + b*D c Bᶜ)) =
        2*b*d*A.card*((p:ℤ)-A.card)*(∑ x, (f x)^2)) := by
  intro p _ A B f hA hB hAc hBc hf Y T D b d
  classical
  have bij : ∀ c : ZMod p, c ≠ 0 → ∀ (i : ZMod p) (ψ : ZMod p → ℤ),
      ∑ j, ψ (c * (j + i)) = ∑ x, ψ x := by
    intro c hc i ψ
    have hb : Function.Bijective (fun j : ZMod p => c * (j + i)) := by
      rw [← Finite.injective_iff_bijective]
      intro j1 j2 h
      have h' : j1 + i = j2 + i := mul_left_cancel₀ hc h
      exact add_right_cancel h'
    exact Fintype.sum_bijective (fun j => c * (j + i)) hb (fun j => ψ (c * (j + i))) ψ (fun j => rfl)
  have sumY : ∀ c : ZMod p, c ≠ 0 → ∑ j, Y c j = 0 := by
    intro c hc
    simp only [Y]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [bij c hc i f, hf]
  have Dform : ∀ (g : ZMod p → ℤ) (S : Finset (ZMod p)),
      ∑ j ∈ S, ∑ k ∈ S, (g j - g k)^2 = 2 * (S.card : ℤ) * (∑ j ∈ S, (g j)^2) - 2 * (∑ j ∈ S, g j)^2 := by
    intro g S
    have e : ∀ j k, (g j - g k)^2 = (g j)^2 + (g k)^2 - 2 * (g j * g k) := fun j k => by ring
    simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, sq (∑ j ∈ S, g j), Finset.sum_mul_sum]
    rw [← Finset.sum_mul, ← Finset.sum_mul_sum]
    ring
  let N : ℤ := ∑ x, (f x)^2
  let C : ZMod p → ℤ := fun t => ∑ x, f x * f (x + t)
  have sumC : ∑ t, C t = 0 := by
    simp only [C]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro x _
    have hs : ∑ i, f (x + i) = ∑ i, f i := Equiv.sum_comp (Equiv.addLeft x) f
    rw [← Finset.mul_sum, hs, hf, mul_zero]
  have C0 : C 0 = N := by
    simp only [C, N, add_zero, sq]
  have sqx : ∀ c : ZMod p, c ≠ 0 → ∑ j, (Y c j)^2 = ∑ i ∈ A, ∑ i' ∈ A, C (c * (i' - i)) := by
    intro c hc
    simp only [Y, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i' _
    have : ∀ j, f (c * (j + i)) * f (c * (j + i')) =
        (fun x => f x * f (x + c * (i' - i))) (c * (j + i)) := by
      intro j
      simp only []
      congr 2
      ring
    rw [Finset.sum_congr rfl (fun j _ => this j)]
    exact bij c hc i (fun x => f x * f (x + c * (i' - i)))
  have sumc : ∀ δ : ZMod p, ∑ c ∈ Finset.univ.erase 0, C (c * δ) = (if δ = 0 then (p:ℤ) * N else 0) - N := by
    intro δ
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ 0), zero_mul, C0]
    congr 1
    by_cases hδ : δ = 0
    · subst hδ
      simp only [mul_zero, C0, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, if_true]
    · rw [if_neg hδ]
      have hb : Function.Bijective (fun c : ZMod p => c * δ) := by
        rw [← Finite.injective_iff_bijective]
        intro c1 c2 h
        exact mul_right_cancel₀ hδ h
      rw [Fintype.sum_bijective (fun c => c * δ) hb (fun c => C (c * δ)) C (fun c => rfl), sumC]
  have main4 : ∑ c ∈ Finset.univ.erase 0, ∑ j, (Y c j)^2 = (A.card : ℤ) * ((p:ℤ) - A.card) * N := by
    rw [Finset.sum_congr rfl (fun c hc => sqx c (Finset.ne_of_mem_erase hc)), Finset.sum_comm]
    have : ∀ i ∈ A, ∑ c ∈ Finset.univ.erase 0, ∑ i' ∈ A, C (c * (i' - i)) = (p:ℤ) * N - A.card * N := by
      intro i hi
      rw [Finset.sum_comm]
      simp_rw [sumc, sub_eq_zero]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' A i, if_pos hi]
      simp
    rw [Finset.sum_congr rfl this]
    simp
    ring
  have perc : ∀ c ∈ Finset.univ.erase (0 : ZMod p), (2:ℤ)*p*(T c)^2 + d*D c B + b*D c Bᶜ =
      2 * b * d * ∑ j, (Y c j)^2 := by
    intro c hc
    have hc0 := Finset.ne_of_mem_erase hc
    simp only [D]
    rw [Dform, Dform]
    have h1 := Finset.sum_add_sum_compl B (Y c)
    rw [sumY c hc0] at h1
    have h2 := Finset.sum_add_sum_compl B (fun j => (Y c j)^2)
    have hbd : b + d = p := by
      simp only [b, d]
      rw [Finset.card_compl, ZMod.card]
      have : B.card ≤ p := hBc.le
      push_cast [this]
      ring
    have hT : T c = ∑ j ∈ B, Y c j := rfl
    have hcomp : ∑ j ∈ Bᶜ, Y c j = - T c := by rw [hT]; linarith
    rw [← hT, hcomp, ← h2]
    have hb' : (B.card : ℤ) = b := rfl
    have hd' : ((Bᶜ).card : ℤ) = d := rfl
    rw [hb', hd', ← hbd]
    ring
  rw [Finset.sum_congr rfl perc, ← Finset.mul_sum, main4]
  ring
