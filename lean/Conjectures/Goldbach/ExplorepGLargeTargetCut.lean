import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

theorem Conjectures.Goldbach.ExplorepGLargeTargetCut : (by
  classical
  exact ∀ N : ℕ, 16 ≤ N → Even N →
    let V := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ p ^ 2 ≤ N ∧ ¬ p ∣ N)
    let f := fun p : ℕ => Nat.minFac (N - p)
    ∀ B : ℕ, (∀ p ∈ V, p ≤ B) → ∀ T : Finset ℕ, T ⊆ V → (∀ q ∈ T, B < 2*q) →
    let A := V.filter (fun p => f p ∈ T)
    Set.InjOn f (A : Set ℕ) ∧ A.card ≤ T.card) := by
  classical
  intro N _ hN V f B hB T hT hlarge A
  have hVle {p : ℕ} (hp : p ∈ V) : p ≤ N := by
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hVodd {p : ℕ} (hp : p ∈ V) : p % 2 = 1 := by
    have hh := (Finset.mem_filter.mp hp).2
    have htwo : p ≠ 2 := by
      intro h
      exact hh.2.2 (h.symm ▸ hN.two_dvd)
    exact Nat.odd_iff.mp (hh.1.odd_of_ne_two htwo)
  have ordered {p r : ℕ} (hp : p ∈ A) (hr : r ∈ A) (h : p ≤ r)
      (he : f p = f r) : p = r := by
    have hpV := (Finset.mem_filter.mp hp).1
    have hrV := (Finset.mem_filter.mp hr).1
    have hqT := (Finset.mem_filter.mp hp).2
    have hb := hlarge (f p) hqT
    have hoddq := hVodd (hT hqT)
    have hoddp := hVodd hpV
    have hoddr := hVodd hrV
    have hrB := hB r hrV
    have hpN := hVle hpV
    have hrN := hVle hrV
    have hd1 : f p ∣ N-p := Nat.minFac_dvd _
    have hd2 : f p ∣ N-r := he.symm ▸ Nat.minFac_dvd (N-r)
    have hd : f p ∣ r-p := by
      rw [show r-p = (N-p)-(N-r) by omega]
      exact Nat.dvd_sub hd1 hd2
    obtain ⟨k,hk⟩ := hd
    by_contra hn
    have hk0 : 0 < k := by
      by_contra! h0
      have hzero : k = 0 := by omega
      simp only [hzero, Nat.mul_zero] at hk
      omega
    have hk2 : k < 2 := by
      by_contra! h0
      have hx := Nat.mul_le_mul_left (f p) h0
      omega
    have hgap : r-p = f p := by
      simpa only [show k = 1 by omega, Nat.mul_one] using hk
    omega
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro p hp r hr he
    exact (le_total p r).elim (fun h => ordered hp hr h he)
      (fun h => (ordered hr hp h he.symm).symm)
  exact ⟨hinj, Finset.card_le_card_of_injOn f
    (fun _ hp => (Finset.mem_filter.mp hp).2) hinj⟩
