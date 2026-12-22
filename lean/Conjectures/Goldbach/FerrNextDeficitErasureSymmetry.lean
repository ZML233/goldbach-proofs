import Conjectures.Goldbach.FerrNextDeficitErasurePivot
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators

namespace FerrEraseSymm

theorem signal_reflect (N k : ℕ) (hN : 0 < N) (hk : k ≤ N) (u : ℕ → ℝ) :
    Defect.S N u (N-k) = - Defect.S N u k := by
  have hreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold Defect.S
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hh : Defect.sn N (N-k) x = - Defect.sn N k x := by
    unfold Defect.sn
    rw [Nat.cast_sub hk, show
      2 * Real.pi * ((N : ℝ) - (k : ℝ)) * (x : ℝ) / (N : ℝ) =
      (x : ℝ) * (2 * Real.pi) - 2 * Real.pi * (k : ℝ) * (x : ℝ) / (N : ℝ) by
        field_simp [hreal]]
    exact Real.sin_nat_mul_two_pi_sub _ x
  rw [hh, mul_neg]

theorem sum_reflect {R : Type*} [AddCommMonoid R] (N : ℕ) (B : Finset ℕ)
    (hB : ∀ k ∈ B, k ≤ N ∧ 2*k ≠ N ∧ N-k ∈ B)
    (f : ℕ → R) (h : ∀ k ∈ B, f k = f (N-k)) :
    let L := B.filter (fun k => 2*k < N)
    (∑ k ∈ B, f k) = (∑ k ∈ L, f k) + ∑ k ∈ L, f k := by
  classical
  intro L
  let U := B.filter (fun k => ¬ 2*k < N)
  have hLU (x : ℕ) (hx : x ∈ L) : N-x ∈ U := by
    have hx' := Finset.mem_filter.mp hx
    have hh := hB x hx'.1
    exact Finset.mem_filter.mpr ⟨hh.2.2,by omega⟩
  have hUL (x : ℕ) (hx : x ∈ U) : N-x ∈ L := by
    have hx' := Finset.mem_filter.mp hx
    have hh := hB x hx'.1
    exact Finset.mem_filter.mpr ⟨hh.2.2,by omega⟩
  have hU : (∑ k ∈ U, f k) = ∑ k ∈ L, f k := by
    apply Finset.sum_nbij' (fun k => N-k) (fun k => N-k) hUL hLU
    · intro x hx
      have hh := hB x (Finset.mem_filter.mp hx).1
      omega
    · intro x hx
      have hh := hB x (Finset.mem_filter.mp hx).1
      omega
    · intro x hx
      exact h x (Finset.mem_filter.mp hx).1
  calc
    _ = (∑ k ∈ L, f k) + ∑ k ∈ U, f k :=
      (Finset.sum_filter_add_sum_filter_not B (fun k => 2*k < N) f).symm
    _ = _ := by rw [hU]

theorem bound (N : ℕ) (hN : 8 ≤ N) (B : Finset ℕ) (hb : B ⊆ Defect.K N)
    (hH : Defect.supp N = ∅)
    (hs : ∀ k ∈ B, 0 < k ∧ 2*k ≠ N ∧ N-k ∈ B)
    (m : ℕ) (u : Fin m → ℕ → ℝ) :
    2 * (Matrix.of (fun i j => Defect.loss N B (u i) (u j)) : Matrix (Fin m) (Fin m) ℝ).rank
      ≤ B.card := by
  classical
  let L := B.filter (fun k => 2*k < N)
  have hb' (k : ℕ) (hk : k ∈ B) : k ≤ N ∧ 2*k ≠ N ∧ N-k ∈ B := by
    exact ⟨(Finset.mem_range.mp (hb hk)).le, (hs k hk).2⟩
  have hc : B.card = L.card + L.card := by
    simpa [L] using (sum_reflect N B hb' (fun _ => (1 : ℕ)) (fun _ _ => rfl))
  let U : Matrix (Fin m) L ℝ := Matrix.of (fun i k => (2 / (N:ℝ) * 2) * Defect.S N (u i) k)
  let V : Matrix L (Fin m) ℝ := Matrix.of (fun k j => Defect.S N (u j) k)
  have hmat : (Matrix.of (fun i j => Defect.loss N B (u i) (u j)) : Matrix (Fin m) (Fin m) ℝ)
      = U * V := by
    ext i j
    change Defect.loss N B (u i) (u j) = ∑ k : L,
      ((2 / (N:ℝ) * 2) * Defect.S N (u i) k) * Defect.S N (u j) k
    rw [Defect.erase N hN B hb, hH]
    simp only [Finset.sum_empty, mul_zero, zero_add]
    have hl : (∑ k : L, ((2 / (N:ℝ) * 2) * Defect.S N (u i) k) * Defect.S N (u j) k) =
        ∑ k ∈ L, ((2 / (N:ℝ) * 2) * Defect.S N (u i) k) * Defect.S N (u j) k :=
      Finset.sum_coe_sort L (fun k : ℕ => ((2 / (N:ℝ) * 2) * Defect.S N (u i) k) * Defect.S N (u j) k)
    rw [hl]
    have hr := sum_reflect N B hb' (fun k => Defect.S N (u i) k * Defect.S N (u j) k)
      (fun k hk => by simp [signal_reflect N k (by omega) (hb' k hk).1])
    rw [hr]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  rw [hmat, hc]
  have h : (U * V).rank ≤ L.card := by
    calc
      _ ≤ U.rank := Matrix.rank_mul_le_left _ _
      _ ≤ Fintype.card L := Matrix.rank_le_card_width _
      _ = _ := Fintype.card_coe L
  omega

end FerrEraseSymm


theorem Conjectures.Goldbach.FerrNextDeficitErasureSymmetry : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let M := fun x : ℕ => P x + P (N-x)
    let H := X.filter (fun x => x.Prime ∧ (N-x).Prime)
    let S := fun (u : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, u x * (P x - P (N-x)) * Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ))
    let D := fun (u v : ℕ → ℝ) => (∑ x ∈ X, u x * v x * M x) - 2 / (N:ℝ) * ∑ k ∈ K, S u k * S v k
    ∀ B : Finset ℕ, B ⊆ K →
    let E := fun (u v : ℕ → ℝ) => (∑ x ∈ X, u x * v x * M x) - 2 / (N:ℝ) * ∑ k ∈ K \ B, S u k * S v k
    H = ∅ → (∀ k ∈ B, 0 < k ∧ 2*k ≠ N ∧ N-k ∈ B) →
    ∀ (m : ℕ) (u : Fin m → ℕ → ℝ),
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of (fun i j => E (u i) (u j))
    2 * A.rank ≤ B.card) := by
  classical
  intro N hN _ X K P M H S _D B hb E hH hs m u A
  exact FerrEraseSymm.bound N hN B hb hH hs m u
