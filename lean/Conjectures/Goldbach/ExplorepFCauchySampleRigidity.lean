import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Polynomial

private theorem cauchyRigidity (S J : Finset ℝ) (c : ℝ → ℝ)
    (hS : ∀ y ∈ S, 0 ≤ y) (hcards : S.card ≤ J.card)
    (hJ : ∀ t ∈ J, 0 < t)
    (hvanish : ∀ t ∈ J, (∑ y ∈ S, c y / (t + y)) = 0) :
    ∀ y ∈ S, c y = 0 := by
  classical
  intro y hy
  let Q : ℝ[X] := ∑ z ∈ S, C (c z) * ∏ v ∈ S.erase z, (X + C v)
  have heval (t : ℝ) :
      Q.eval t = ∑ z ∈ S, c z * ∏ v ∈ S.erase z, (t + v) := by
    change evalRingHom t (∑ z ∈ S, C (c z) * ∏ v ∈ S.erase z, (X + C v)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro z _
    change eval t (C (c z) * ∏ v ∈ S.erase z, (X + C v)) = _
    rw [eval_mul, eval_C, eval_prod]
    simp
  have hdegree : Q.natDegree ≤ S.card - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro z hz
    calc
      _ ≤ (∏ v ∈ S.erase z, (X + C v)).natDegree := natDegree_C_mul_le _ _
      _ ≤ ∑ v ∈ S.erase z, (X + C v : ℝ[X]).natDegree := natDegree_prod_le _ _
      _ = S.card - 1 := by simp [Finset.card_erase_of_mem hz]
  have hroots (t : ℝ) (ht : t ∈ J) : Q.eval t = 0 := by
    have hpos (z : ℝ) (hz : z ∈ S) : t + z ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg (hJ t ht) (hS z hz))
    rw [heval]
    calc
      _ = ∑ z ∈ S, (c z / (t + z)) * ∏ v ∈ S, (t + v) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [← Finset.mul_prod_erase S (fun v => t + v) hz, ← mul_assoc,
          div_mul_cancel₀ _ (hpos z hz)]
      _ = 0 := by rw [← Finset.sum_mul, hvanish t ht, zero_mul]
  have hQ : Q = 0 := by
    by_contra hne
    have hbound : J.card ≤ Q.natDegree :=
      card_le_degree_of_subset_roots (p := Q) (Z := J) fun t ht =>
        (mem_roots hne).mpr (hroots t ht)
    have hcard : 0 < S.card := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  have hvalue : c y * ∏ z ∈ S.erase y, (-y + z) = 0 := by
    have h := heval (-y)
    rw [hQ, eval_zero] at h
    rw [Finset.sum_eq_single_of_mem y hy] at h
    · exact h.symm
    · intro z _ hne
      have hprod : (∏ v ∈ S.erase z, (-y + v)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hy⟩) (neg_add_cancel y)
      rw [hprod, mul_zero]
  have hnonzero : (∏ z ∈ S.erase y, (-y + z)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz he
    exact (Finset.mem_erase.mp hz).1 (by linarith)
  exact (mul_eq_zero.mp hvalue).resolve_right hnonzero

private theorem fiberRigidity (A : Finset ℕ) (x : ℕ → ℝ) (J : Finset ℝ) (w : ℕ → ℝ)
    (hx : ∀ m ∈ A, 0 ≤ x m) (hcard : (A.image x).card ≤ J.card)
    (ht : ∀ t ∈ J, 0 < t)
    (hs : ∀ t ∈ J, (∑ m ∈ A, w m / (t + x m)) = 0) :
    ∀ y ∈ A.image x, (∑ m ∈ A.filter (fun m => x m = y), w m) = 0 := by
  classical
  apply cauchyRigidity (A.image x) J (fun y => ∑ m ∈ A.filter (fun m => x m = y), w m)
  · intro y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    exact hx m hm
  · exact hcard
  · exact ht
  · intro t hmem
    rw [← hs t hmem]
    calc
      _ = ∑ y ∈ A.image x, ∑ m ∈ A.filter (fun m => x m = y), w m / (t + x m) := by
        apply Finset.sum_congr rfl
        intro y _
        simp only [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m hm
        rw [(Finset.mem_filter.mp hm).2]
      _ = _ :=
        Finset.sum_fiberwise_of_maps_to (fun _ hm => Finset.mem_image_of_mem x hm) _

theorem Conjectures.Goldbach.ExplorepFCauchySampleRigidity : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let B := A.filter (fun m => m.Prime)
    let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
    let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
    let X := A.image x
    ∀ (J : Finset ℝ) (w : ℕ → ℝ), X.card ≤ J.card → (∀ t ∈ J, 0 < t) →
    (∀ t ∈ J, (∑ m ∈ A, w m/(t+x m)) = 0) →
    ∀ y ∈ X, (∑ m ∈ A.filter (fun m => x m = y), w m) = 0) := by
  classical
  intro N _ _ A B d x X J w hcard ht hs
  apply fiberRigidity A x J w _ hcard ht hs
  intro m _
  exact div_nonneg (sq_nonneg _) (by exact_mod_cast Nat.zero_le m)
