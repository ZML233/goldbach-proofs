import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

open scoped BigOperators

private lemma energy_eq (A E C : Finset ℤ)
    (hC : ∀ e ∈ E, ∀ a ∈ A, e - a ∈ C) :
    (∑ d ∈ C, ((E ×ˢ A).filter (fun z => z.1 - z.2 = d)).card ^ 2) =
      ∑ e ∈ E, ∑ f ∈ E, ((A ×ˢ A).filter (fun z => z.1 - z.2 = e - f)).card := by
  classical
  let P : Finset (ℤ × ℤ) := E ×ˢ A
  let Q : Finset (ℤ × ℤ) := A ×ˢ A
  let δ : ℤ × ℤ → ℤ := fun z => z.1 - z.2
  let g : ℤ → ℕ := fun d => (P.filter (fun z => δ z = d)).card
  let r : ℤ → ℕ := fun d => (Q.filter (fun z => δ z = d)).card
  have hg_eq : ∀ d : ℤ, g d = ∑ z ∈ P, if δ z = d then 1 else 0 := by
    intro d
    simpa [g] using Finset.card_filter (fun z : ℤ × ℤ => δ z = d) P
  have hterm : ∀ z w : ℤ × ℤ, z ∈ P → w ∈ P →
      ∑ d ∈ C, (if δ z = d then (1 : ℕ) else 0) * (if δ w = d then 1 else 0)
        = if δ z = δ w then (1 : ℕ) else 0 := by
    intro z w hz hw
    have hzmem : z.1 ∈ E ∧ z.2 ∈ A := by simpa [P] using hz
    have hδC : δ z ∈ C := by simpa [δ] using hC z.1 hzmem.1 z.2 hzmem.2
    by_cases heq : δ z = δ w
    · rw [if_pos heq]
      rw [Finset.sum_eq_single (δ z)]
      · simp [heq]
      · intro b hb hbne
        have hnb : ¬ δ z = b := fun h => hbne h.symm
        simp [hnb]
      · intro hnot
        exact absurd hδC hnot
    · have hzero : ∀ d ∈ C, (if δ z = d then (1 : ℕ) else 0) * (if δ w = d then 1 else 0) = 0 := by
        intro d hd
        by_cases h1 : δ z = d
        · have h2 : ¬ δ w = d := by
            intro h2
            exact heq (h1.trans h2.symm)
          simp [h1, h2]
        · simp [h1]
      rw [Finset.sum_eq_zero hzero, if_neg heq]
  have hEnergy : ∑ d ∈ C, (g d) ^ 2 = ∑ e ∈ E, ∑ f ∈ E, r (e - f) := by
    have h1 : ∑ d ∈ C, (g d) ^ 2 = ∑ d ∈ C, ∑ z ∈ P, ∑ w ∈ P,
        (if δ z = d then (1 : ℕ) else 0) * (if δ w = d then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [pow_two, hg_eq d, Finset.sum_mul_sum]
    rw [h1]
    have h2 : ∑ d ∈ C, ∑ z ∈ P, ∑ w ∈ P,
        (if δ z = d then (1 : ℕ) else 0) * (if δ w = d then 1 else 0)
        = ∑ z ∈ P, ∑ w ∈ P, ∑ d ∈ C,
        (if δ z = d then (1 : ℕ) else 0) * (if δ w = d then 1 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z hz
      rw [Finset.sum_comm]
    rw [h2]
    have h3 : ∑ z ∈ P, ∑ w ∈ P, ∑ d ∈ C,
        (if δ z = d then (1 : ℕ) else 0) * (if δ w = d then 1 else 0)
        = ∑ z ∈ P, ∑ w ∈ P, if δ z = δ w then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro w hw
      exact hterm z w hz hw
    rw [h3]
    have hstep1 : ∑ z ∈ P, ∑ w ∈ P, (if δ z = δ w then (1 : ℕ) else 0)
        = ∑ e ∈ E, ∑ a ∈ A, ∑ f ∈ E, ∑ b ∈ A,
            (if e - a = f - b then (1 : ℕ) else 0) := by
      simp only [P, δ, Finset.sum_product]
    rw [hstep1]
    have hstep2 : ∑ e ∈ E, ∑ a ∈ A, ∑ f ∈ E, ∑ b ∈ A,
        (if e - a = f - b then (1 : ℕ) else 0)
        = ∑ e ∈ E, ∑ f ∈ E, ∑ a ∈ A, ∑ b ∈ A,
            (if a - b = e - f then (1 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f hf
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      have hiff : (e - a = f - b) ↔ (a - b = e - f) := by omega
      simp [hiff]
    rw [hstep2]
    apply Finset.sum_congr rfl
    intro e he
    apply Finset.sum_congr rfl
    intro f hf
    have hr : r (e - f) = ∑ a ∈ A, ∑ b ∈ A, (if a - b = e - f then (1 : ℕ) else 0) := by
      simp only [r, Q, Finset.card_filter, Finset.sum_product, δ]
    rw [hr]
  simpa [g, r] using hEnergy

private lemma arith_le (g k : ℕ) : g + 2*k*g ≤ g^2 + k^2 + k := by
  have hx : 0 ≤ ((g:ℤ) - k) * ((g:ℤ) - k - 1) := by
    by_cases h : (g:ℤ) - k ≤ 0
    · have h2 : (g:ℤ) - k - 1 ≤ 0 := by omega
      exact mul_nonneg_of_nonpos_of_nonpos h h2
    · have h1 : 0 ≤ (g:ℤ) - k := by omega
      have h2 : 0 ≤ (g:ℤ) - k - 1 := by omega
      exact mul_nonneg h1 h2
  have hcast : ((g + 2*k*g : ℕ) : ℤ) ≤ ((g^2 + k^2 + k : ℕ) : ℤ) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

theorem Conjectures.Goldbach.Hpi18aLoadPrice : (by
  classical
  exact
    ∀ A B E U : Finset ℤ, B ⊆ U →
    (∀ e ∈ E, ∀ a ∈ A, e-a ∈ U ∧ e-a ∉ B) →
    let r := fun d : ℤ => ((A ×ˢ A).filter (fun z => z.1-z.2 = d)).card
    ∀ k : ℤ → ℕ,
    let c := fun e : ℤ => ∑ a ∈ A, (2*k (e-a)+1)
    let K := ∑ z ∈ U \ B, k z * (k z + 1)
    (∑ e ∈ E, c e) ≤ K + ∑ e ∈ E, ∑ f ∈ E, r (e-f)) := by
  classical
  intro A B E U hBU hEA
  dsimp only
  intro k
  set C : Finset ℤ := U \ B with hCdef
  have hC : ∀ e ∈ E, ∀ a ∈ A, e - a ∈ C := by
    intro e he a ha
    have h := hEA e he a ha
    rw [hCdef]
    exact Finset.mem_sdiff.2 ⟨h.1, h.2⟩
  let P : Finset (ℤ × ℤ) := E ×ˢ A
  let δ : ℤ × ℤ → ℤ := fun z => z.1 - z.2
  let g : ℤ → ℕ := fun d => (P.filter (fun z => δ z = d)).card
  have hmap : ∀ z ∈ P, δ z ∈ C := by
    intro z hz
    have hz' : z.1 ∈ E ∧ z.2 ∈ A := by simpa [P] using hz
    simpa [δ] using hC z.1 hz'.1 z.2 hz'.2
  have hprice : ∑ e ∈ E, ∑ a ∈ A, (2 * k (e - a) + 1)
      = ∑ d ∈ C, g d * (2 * k d + 1) := by
    have hPsum : ∑ e ∈ E, ∑ a ∈ A, (2 * k (e - a) + 1)
        = ∑ z ∈ P, (2 * k (δ z) + 1) := by
      simp only [P, δ, Finset.sum_product]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := P) (t := C) (g := δ) hmap
      (fun z => 2 * k (δ z) + 1)
    rw [hPsum, ← hfib]
    apply Finset.sum_congr rfl
    intro d hd
    have hcongr : ∑ z ∈ P.filter (fun z => δ z = d), (2 * k (δ z) + 1)
        = ∑ z ∈ P.filter (fun z => δ z = d), (2 * k d + 1) := by
      apply Finset.sum_congr rfl
      intro z hz
      have hz' := (Finset.mem_filter.1 hz).2
      rw [hz']
    rw [hcongr, Finset.sum_const]
    simp [g, nsmul_eq_mul]
  have hLHS : ∑ e ∈ E, ∑ a ∈ A, (2 * k (e - a) + 1)
      = ∑ d ∈ C, (g d + 2 * k d * g d) := by
    rw [hprice]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  have hle : ∑ d ∈ C, (g d + 2 * k d * g d)
      ≤ ∑ d ∈ C, ((g d) ^ 2 + (k d) ^ 2 + k d) := by
    apply Finset.sum_le_sum
    intro d hd
    exact arith_le (g d) (k d)
  have hK : ∑ d ∈ C, ((k d) ^ 2 + k d) = ∑ z ∈ U \ B, k z * (k z + 1) := by
    rw [hCdef]
    apply Finset.sum_congr rfl
    intro z hz
    ring
  calc
    ∑ e ∈ E, ∑ a ∈ A, (2 * k (e - a) + 1)
        = ∑ d ∈ C, (g d + 2 * k d * g d) := hLHS
    _ ≤ ∑ d ∈ C, ((g d) ^ 2 + (k d) ^ 2 + k d) := hle
    _ = ∑ d ∈ C, (g d) ^ 2 + ∑ d ∈ C, ((k d) ^ 2 + k d) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro d hd
          ring
    _ = (∑ e ∈ E, ∑ f ∈ E, ((A ×ˢ A).filter (fun z => z.1 - z.2 = e - f)).card) +
          ∑ z ∈ U \ B, k z * (k z + 1) := by
          rw [energy_eq A E C hC, hK]
    _ = (∑ z ∈ U \ B, k z * (k z + 1)) +
          ∑ e ∈ E, ∑ f ∈ E, ((A ×ˢ A).filter (fun z => z.1 - z.2 = e - f)).card := by
          ring
