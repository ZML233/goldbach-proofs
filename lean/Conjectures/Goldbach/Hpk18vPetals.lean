import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

theorem Conjectures.Goldbach.Hpk18vPetals : (by
  classical
  exact
    ∀ (F G : Finset (Finset ℕ)) (K : Finset ℕ) (w : Finset ℕ → ℕ) (b d : ℕ),
    G ⊆ F → (∀ W ∈ G, K ⊆ W) →
    (∀ x : ℕ, x ∉ K → (∑ W ∈ G.filter (fun W => x ∈ W), w W) ≤ d) →
    d*b < (∑ W ∈ G, w W) →
    let hit := fun (G : Finset (Finset ℕ)) (X : Finset ℕ) =>
      ∀ W ∈ G, (W ∩ X).Nonempty
    ∀ X : Finset ℕ, X.card ≤ b → (hit F X ↔ hit (insert K (F \ G)) X)) := by
  classical
  intro F G K w b d hGF hKG hw hgt
  dsimp only
  intro X hXcard
  constructor
  · intro hhitF W hW
    rcases Finset.mem_insert.1 hW with hWK | hWnot
    · rw [hWK]
      by_contra hno
      have hxnotK : ∀ x ∈ X, x ∉ K := by
        intro x hxX hxK
        exact hno ⟨x, Finset.mem_inter.2 ⟨hxK, hxX⟩⟩
      have hbound : ∑ W ∈ G, w W ≤
          ∑ x ∈ X, ∑ W ∈ G.filter (fun W => x ∈ W), w W := by
        calc
          ∑ W ∈ G, w W
              ≤ ∑ W ∈ G, ∑ x ∈ X, (if x ∈ W then w W else 0) := by
                apply Finset.sum_le_sum
                intro W hW
                obtain ⟨x, hxWX⟩ := hhitF W (hGF hW)
                have hxW : x ∈ W := (Finset.mem_inter.1 hxWX).1
                have hxX : x ∈ X := (Finset.mem_inter.1 hxWX).2
                have hnonneg : ∀ y ∈ X, 0 ≤ (if y ∈ W then w W else 0) := by
                  intro y hy
                  by_cases hyW : y ∈ W <;> simp [hyW]
                have hle := Finset.single_le_sum
                  (f := fun y => if y ∈ W then w W else 0) hnonneg hxX
                simpa [hxW] using hle
          _ = ∑ x ∈ X, ∑ W ∈ G, (if x ∈ W then w W else 0) := by
                rw [Finset.sum_comm]
          _ = ∑ x ∈ X, ∑ W ∈ G.filter (fun W => x ∈ W), w W := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [← Finset.sum_filter]
      have hle_d : ∑ x ∈ X, ∑ W ∈ G.filter (fun W => x ∈ W), w W ≤ X.card * d := by
        calc
          ∑ x ∈ X, ∑ W ∈ G.filter (fun W => x ∈ W), w W
              ≤ ∑ x ∈ X, d := by
                apply Finset.sum_le_sum
                intro x hx
                exact hw x (hxnotK x hx)
          _ = X.card * d := by
                rw [Finset.sum_const]
                simp [nsmul_eq_mul]
      have hle_bd : X.card * d ≤ b * d := Nat.mul_le_mul_right d hXcard
      have hcontra : ∑ W ∈ G, w W < ∑ W ∈ G, w W := by
        calc
          ∑ W ∈ G, w W ≤ ∑ x ∈ X, ∑ W ∈ G.filter (fun W => x ∈ W), w W := hbound
          _ ≤ X.card * d := hle_d
          _ ≤ b * d := hle_bd
          _ = d * b := Nat.mul_comm b d
          _ < ∑ W ∈ G, w W := hgt
      exact (lt_irrefl _ hcontra)
    · obtain ⟨hWF, hWG⟩ := Finset.mem_sdiff.1 hWnot
      exact hhitF W hWF
  · intro hhitG W hW
    by_cases hWG : W ∈ G
    · obtain ⟨x, hxKX⟩ := hhitG K (Finset.mem_insert_self K (F \ G))
      have hxK : x ∈ K := (Finset.mem_inter.1 hxKX).1
      have hxX : x ∈ X := (Finset.mem_inter.1 hxKX).2
      exact ⟨x, Finset.mem_inter.2 ⟨hKG W hWG hxK, hxX⟩⟩
    · have hWG' : W ∈ F \ G := Finset.mem_sdiff.2 ⟨hW, hWG⟩
      exact hhitG W (Finset.mem_insert_of_mem hWG')
