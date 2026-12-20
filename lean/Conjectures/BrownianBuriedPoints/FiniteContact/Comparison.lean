import Conjectures.BrownianBuriedPoints.FiniteContact.Walk

/-
SPDX-License-Identifier: Apache-2.0
-/

namespace Conjectures.BrownianBuriedPoints.FiniteContactAux.Walk
open Finset
noncomputable section

variable {p x y : ℝ} {n i : ℕ} {D : Finset ℕ}

/-- A minimum propagates to the right, even when the set of outstanding
marks changes. At the upper boundary there is a positive chance to exit. -/
theorem minimum (hp : 0 < p) (hp' : p ≤ 1) (hx : 1 ≤ x)
    (w : Finset ℕ → ℕ → ℝ)
    (step : ∀ A ⊆ range n, ∀ k < n,
      w A (k-1) + (1-p) * w A (k+1) + p * w (A.erase k) (k+1) ≤ 2 * w A k)
    (last : ∀ A ⊆ range n, (1-1/x) * w A (n-1) ≤ w A n)
    (hD : D ⊆ range n) (hi : i ≤ n) : 0 ≤ w D i := by
  let S := (range n).powerset ×ˢ range (n+1)
  have mem (A : Finset ℕ) (k : ℕ) (hA : A ⊆ range n) (hk : k ≤ n) : (A,k) ∈ S :=
    mem_product.mpr ⟨mem_powerset.mpr hA, mem_range.mpr (by dsimp; omega)⟩
  obtain ⟨⟨B,j⟩,hb,hm⟩ := exists_min_image S (fun a => w a.1 a.2) ⟨_, mem D i hD hi⟩
  obtain ⟨hb',hj⟩ := mem_product.mp hb
  have hbD : B ⊆ range n := mem_powerset.mp hb'
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have low (A : Finset ℕ) (hA : A ⊆ range n) (k : ℕ) (hk : k ≤ n) : w B j ≤ w A k :=
    hm _ (mem A k hA hk)
  have prop (k : ℕ) (hjk : j ≤ k) (hkn : k ≤ n) :
      ∃ A ⊆ range n, w A k = w B j := by
    induction k, hjk using Nat.le_induction with
    | base => exact ⟨B,hbD,rfl⟩
    | succ k _ ih =>
      obtain ⟨A,hA,hk⟩ := ih (by omega)
      have he : A.erase k ⊆ range n := (erase_subset _ _).trans hA
      refine ⟨A.erase k,he, le_antisymm ?_ (low _ he _ hkn)⟩
      apply le_of_mul_le_mul_left _ hp
      have h1 := mul_le_mul_of_nonneg_left (low A hA (k+1) hkn) (sub_nonneg.mpr hp')
      linarith only [h1, step A hA k hkn, hk, low A hA (k-1) (by omega)]
  obtain ⟨A,hA,he⟩ := prop n hjn le_rfl
  have hx' : 0 < 1 / x := div_pos zero_lt_one (by linarith)
  have hnn : 0 ≤ 1 - 1 / x := sub_nonneg.mpr (div_le_self zero_le_one hx)
  have h := mul_le_mul_of_nonneg_left (low A hA (n-1) (by omega)) hnn
  refine le_trans ?_ (low D hD i hi)
  apply nonneg_of_mul_nonneg_right _ hx'
  linarith only [last A hA, he, h]

lemma top_all (p : ℝ) (D : Finset ℕ) {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    value p n D x n = delta D / x + (1 - 1/x) * value p n D x (n-1) := by
  cases n with
  | zero =>
    have : 0 < x := by linarith
    simp only [value]
    field_simp
    ring
  | succ n => exact top p D x n

lemma delta_nonneg (D : Finset ℕ) : 0 ≤ delta D := by
  unfold delta
  split <;> norm_num

lemma lower (hp : 0 < p) (hp' : p ≤ 1) (hx : 1 ≤ x)
    (hD : D ⊆ range n) (hi : i ≤ n) : 0 ≤ value p n D x i := by
  refine minimum hp hp' hx (fun A k => value p n A x k)
    (fun A _ _ hk => (harmonic_equation hp hx hk A).ge) ?_ hD hi
  intro A _
  linarith only [top_all p A hx n, div_nonneg (delta_nonneg A) (zero_le_one.trans hx)]

lemma upper (hp : 0 < p) (hp' : p ≤ 1) (hx : 1 ≤ x)
    (hD : D ⊆ range n) (hi : i ≤ n) : value p n D x i ≤ 1 := by
  apply sub_nonneg.mp
  refine minimum hp hp' hx (fun A k => 1 - value p n A x k) ?_ ?_ hD hi
  · intro A _ k hk
    linarith only [harmonic_equation hp hx hk A]
  · intro A _
    have hd : delta A ≤ 1 := by unfold delta; split <;> norm_num
    linarith only [top_all p A hx n, div_le_div_of_nonneg_right hd (zero_le_one.trans hx)]

lemma empty (hp : 0 < p) (hp' : p ≤ 1) (hx : 1 ≤ x)
    (hi : i ≤ n) : value p n ∅ x i = 1 := by
  refine le_antisymm (upper hp hp' hx (empty_subset _) hi) (sub_nonneg.mp ?_)
  refine minimum hp hp' hx (fun _ k => value p n ∅ x k - 1) ?_ ?_ (empty_subset _) hi
  · intro A _ k hk
    have h := harmonic_equation hp hx hk ∅
    rw [erase_empty] at h
    linarith only [h]
  · intro A _
    have h := top_all p ∅ hx n
    simp only [delta, ↓reduceIte] at h
    linarith only [h]

lemma erase_ge (hp : 0 < p) (hp' : p ≤ 1) (hx : 1 ≤ x)
    (hD : D ⊆ range n) (hi : i ≤ n) (j : ℕ) :
    value p n D x i ≤ value p n (D.erase j) x i := by
  apply sub_nonneg.mp
  refine minimum hp hp' hx (fun A k => value p n (A.erase j) x k - value p n A x k)
    ?_ ?_ hD hi
  · intro A _ k hk
    rw [erase_right_comm (a := k) (b := j)]
    linarith only [harmonic_equation hp hx hk A, harmonic_equation hp hx hk (A.erase j)]
  · intro A _
    have he : delta A ≤ delta (A.erase j) := by
      by_cases he : A = ∅
      · simp [he]
      · rw [show delta A = 0 from ite_eq_right he]
        exact delta_nonneg _
    linarith only [top_all p A hx n, top_all p (A.erase j) hx n,
      div_le_div_of_nonneg_right he (zero_le_one.trans hx)]

lemma height_mono (hp : 0 < p) (hp' : p ≤ 1) (hx : 1 ≤ x) (hxy : x ≤ y)
    (hD : D ⊆ range n) (hi : i ≤ n) : value p n D x i ≤ value p n D y i := by
  have hy := hx.trans hxy
  apply sub_nonneg.mp
  refine minimum hp hp' hy (fun A k => value p n A y k - value p n A x k) ?_ ?_ hD hi
  · intro A _ k hk
    linarith only [harmonic_equation hp hx hk A, harmonic_equation hp hy hk A]
  · intro A ha
    by_cases he : A = ∅
    · subst A
      rw [empty hp hp' hy (Nat.sub_le n 1), empty hp hp' hx (Nat.sub_le n 1),
        empty hp hp' hy le_rfl, empty hp hp' hx le_rfl]
      simp
    · have hh := mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (show 0 < x by linarith) hxy)
        (lower hp hp' hx ha (Nat.sub_le n 1))
      have h1 := top_all p A hx n
      have h2 := top_all p A hy n
      simp only [delta,he,↓reduceIte,zero_div] at h1 h2
      linarith only [h1,h2,hh]

/-- A superharmonic function with adequate terminal values dominates
the probability of marking every requested level. -/
lemma comparison (hp : 0 < p) (hp' : p ≤ 1) (w : Finset ℕ → ℕ → ℝ)
    (step : ∀ A ⊆ range n, ∀ k < n,
      w A (k-1) + (1-p) * w A (k+1) + p * w (A.erase k) (k+1) ≤ 2 * w A k)
    (last : ∀ A ⊆ range n, delta A ≤ w A n)
    (hD : D ⊆ range n) (hi : i ≤ n) : value p n D 1 i ≤ w D i := by
  apply sub_nonneg.mp
  refine minimum hp hp' le_rfl (fun A k => w A k - value p n A 1 k) ?_ ?_ hD hi
  · intro A hA k hk
    linarith only [harmonic_equation hp (le_refl (1:ℝ)) hk A, step A hA k hk]
  · intro A hA
    have h := top_all p A le_rfl n
    simp only [div_one, sub_self, zero_mul, add_zero] at h ⊢
    linarith only [h, last A hA]

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux.Walk
