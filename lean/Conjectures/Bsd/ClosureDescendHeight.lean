import Mathlib

/- SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI, openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/RankCircuits/Spectral/Descend.lean.
The number field height is replaced here by a function satisfying the
two specified height bounds. No divisor theory is needed. -/
namespace SmallSystem
open Matrix
variable {K N : Type*} [Field K]

private lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact Real.log_nonneg (by exact_mod_cast h)

variable {J : Type*} [Fintype N] [Fintype J]

lemma exists_small_point [CharZero K] (L : J → N → K) (s : Finset N) :
    ∃ b : N → K, (∀ i, i ∉ s → b i = 0) ∧
      (∀ i, ∃ k : ℕ, k ≤ Fintype.card J ∧ b i = k) ∧
      (∀ j, (∃ i ∈ s, L j i ≠ 0) → L j ⬝ᵥ b ≠ 0) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp, fun _ => ⟨0, by simp⟩, by simp⟩
  | insert i s hi ih =>
    obtain ⟨b, bs, br, bn⟩ := ih
    have ex : ∃ k : Fin (Fintype.card J + 1), ∀ j, L j i ≠ 0 →
        L j ⬝ᵥ b + L j i * (k.val:K) ≠ 0 := by
      by_contra! h
      choose j hn hz using h
      have inj : Function.Injective j := by
        intro k l e
        have ez := (hz k).trans (hz l).symm
        rw [e] at ez
        have := mul_left_cancel₀ (hn l) (add_left_cancel ez)
        ext; exact_mod_cast this
      simpa using Fintype.card_le_of_injective j inj
    obtain ⟨k, hk⟩ := ex
    refine ⟨b + Pi.single i (k.val:K), ?_, ?_, ?_⟩
    · intro i' h
      simp at h
      simp [bs _ h.2, h.1]
    · intro i'
      by_cases e : i' = i
      · exact ⟨_, Nat.le_of_lt_succ k.isLt, by simp [e, bs _ hi]⟩
      · simpa [e] using br i'
    · rintro j ⟨i', hi', ne⟩
      rw [dotProduct_add, dotProduct_single]
      by_cases nz : L j i ≠ 0
      · exact hk j nz
      · rcases Finset.mem_insert.mp hi' with rfl|hm
        · exact (nz ne).elim
        · simp [not_ne_iff.mp nz, bn j ⟨_, hm, ne⟩]

private lemma duality [DecidableEq N] (A : Matrix N N K) (h : A.det ≠ 0)
    (v b : N → K) :
    v ⬝ᵥ A.cramer b = Aᵀ.cramer v ⬝ᵥ b := by
  have ht := mulVec_cramer Aᵀ v
  rw [mulVec_transpose, det_transpose] at ht
  apply smul_right_injective _ h
  dsimp only
  rw [← smul_dotProduct, ← ht, ← dotProduct_mulVec, mulVec_cramer, dotProduct_smul]

variable {I : Type*}

private lemma chooseBasis [DecidableEq N] (ht : K → ℝ)
    (hht_nat : ∀ n : ℕ, ht (n : K) = Real.log n) {H : ℝ} (hH : 0 ≤ H)
    (u : I → N → K) (hu : ∀ i k, ht (u i k) ≤ H) :
    ∃ (A : Matrix N N K) (s : Finset N),
      A.det ≠ 0 ∧ (∀ k l, ht (A k l) ≤ H) ∧
      (∀ k ∉ s, A k ∈ Set.range u) ∧ (∀ i k, k ∈ s → Aᵀ.cramer (u i) k = 0) := by
  classical
  have h : ∃ r, ∃ (A : Matrix N N K) (s : Finset N), s.card = r ∧
      A.det ≠ 0 ∧ (∀ k l, ht (A k l) ≤ H) ∧ (∀ k ∉ s, A k ∈ Set.range u) := by
    refine ⟨_, 1, Finset.univ, rfl, by simp, ?_, by simp⟩
    intro k l
    rw [Matrix.one_apply]
    have h₀ : ht 0 = 0 := by simpa using hht_nat 0
    have h₁ : ht 1 = 0 := by simpa using hht_nat 1
    split <;> simpa only [h₀,h₁] using hH
  obtain ⟨A, s, hr, hd, ha, hm⟩ := Nat.find_spec h
  refine ⟨A, s, hd, ha, hm, fun i k hk => ?_⟩
  rw [cramer_transpose_apply]
  by_contra hn
  apply (hr ▸ Finset.card_erase_lt_of_mem hk).not_ge
  refine Nat.find_min' h ⟨_, s.erase k, rfl, hn, ?_, ?_⟩
  · intro k' l
    rw [updateRow_apply]
    split
    · apply hu
    · apply ha
  · intro k' hk'
    by_cases e : k' = k
    · exact ⟨i, funext fun l => by simp [updateRow_apply, e]⟩
    · have he : A.updateRow k (u i) k' = A k' :=
        funext fun l => by simp [updateRow_apply, e]
      rw [he]
      exact hm _ (fun h' => hk' (Finset.mem_erase.mpr ⟨e, h'⟩))

end SmallSystem

open Matrix SmallSystem

theorem Conjectures.Bsd.ClosureDescendHeight : (by
  classical
  exact
    ∀ {K : Type*} {C : Type*} [Field K] [CharZero K] [Field C]
        {I : Type*} {N : Type*} {J : Type*} [Fintype N] [Fintype J] [DecidableEq N]
        (φ : K →+* C) (u : I → N → K) (w : J → N → K)
        (ht : K → ℝ) (hht_nat : ∀ n : ℕ, ht (n : K) = Real.log n)
        (hht_det : ∀ (A : Matrix N N K) (B : ℝ), (∀ i j, ht (A i j) ≤ B) →
          ht A.det ≤ (Fintype.card N : ℝ) ^ 2 * (B + 1))
        {H : ℝ} (hH : 0 ≤ H) (hu : ∀ i k, ht (u i k) ≤ H)
        (x : N → C) (hz : ∀ i, (φ ∘ u i) ⬝ᵥ x = 0) (hn : ∀ j, (φ ∘ w j) ⬝ᵥ x ≠ 0),
        ∃ y : N → K, (∀ i, u i ⬝ᵥ y = 0) ∧ (∀ j, w j ⬝ᵥ y ≠ 0) ∧
          (∀ k, ht (y k) ≤ (Fintype.card N : ℝ) ^ 2 * (H + Real.log (Fintype.card J) + 1))) := by
  intro K C _ _ _ I N J _ _ _ φ u w ht hht_nat hht_det H hH hu x hz hn
  classical
  obtain ⟨A, s, hd, ha, hm, he⟩ := chooseBasis ht hht_nat hH u hu
  obtain ⟨b, hb, hr, hg⟩ := exists_small_point (fun j => Aᵀ.cramer (w j)) s
  refine ⟨A.cramer b, ?_, ?_, ?_⟩
  · intro i
    rw [duality _ hd]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ s
    · rw [he _ _ hk, zero_mul]
    · rw [hb _ hk, mul_zero]
  · intro j
    rw [duality _ hd]
    apply hg
    let v := Aᵀ.cramer (w j)
    change ∃ k ∈ s, v k ≠ 0
    by_contra! h
    apply smul_ne_zero ((map_ne_zero φ).mpr hd) (hn j)
    have ht : v ᵥ* A = A.det • w j := by
      rw [← mulVec_transpose, show v = Aᵀ.cramer (w j) from rfl, mulVec_cramer, det_transpose]
    have ht' : φ ∘ v ᵥ* (A.map φ) = φ A.det • (φ ∘ w j) := funext fun l => by
      rw [← RingHom.map_vecMul, ht]
      simp
    rw [← smul_dotProduct, ← ht', ← dotProduct_mulVec]
    apply Finset.sum_eq_zero
    intro k _
    change φ (v k) * ((φ ∘ A k) ⬝ᵥ x) = 0
    by_cases hk : k ∈ s
    · rw [h k hk, map_zero, zero_mul]
    · obtain ⟨i, eq⟩ := hm k hk
      rw [← eq, hz, mul_zero]
  · intro k
    rw [cramer_apply]
    apply hht_det
    intro l k'
    rw [updateCol_apply]
    split
    · obtain ⟨n, le, eq⟩ := hr l
      rw [eq, hht_nat]
      refine le_add_of_nonneg_of_le hH ?_
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simpa using log_nat_nonneg (Fintype.card J)
      · exact Real.log_le_log (by positivity) (by exact_mod_cast le)
    · exact le_add_of_le_of_nonneg (ha _ _) (log_nat_nonneg _)
