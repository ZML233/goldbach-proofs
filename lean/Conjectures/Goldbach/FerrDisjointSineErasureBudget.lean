import Mathlib

section
noncomputable section
namespace FiniteSine
open Finset

def X (N : ℕ) := Ico 1 (N/2)
def K (N : ℕ) := range N
def P (x : ℕ) := if x.Prime then (1:ℝ) else 0
def d (N x : ℕ) := P x - P (N-x)
def sn (N k x : ℕ) := Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / N)
def S (N : ℕ) (w : ℕ → ℝ) (k : ℕ) := ∑ x ∈ X N, w x * d N x * sn N k x
def F (N : ℕ) (A : Finset ℕ) (k : ℕ) := S N (fun x => if x ∈ A then 1 else 0) k
def D (N : ℕ) (A : Finset ℕ) := ∑ x ∈ A, (d N x)^2
def M (N : ℕ) (A : Finset ℕ) := ∑ x ∈ A, (P x + P (N-x))
def H (N : ℕ) (A : Finset ℕ) := ∑ x ∈ A, P x * P (N-x)

lemma F_eq {N : ℕ} {A : Finset ℕ} (hA : A ⊆ X N) (k : ℕ) :
    F N A k = ∑ x ∈ A, d N x * sn N k x := by
  unfold F S
  rw [← sum_subset hA]
  · exact sum_congr rfl fun x hx => by simp [hx]
  · exact fun x _ hx => by simp [hx]
end FiniteSine
end
end

section
noncomputable section
namespace FiniteSine
open Finset

private lemma one_bin {N : ℕ} {A : Finset ℕ} (hA : A ⊆ X N) (k : ℕ) :
    (F N A k)^2 / D N A ≤ (A.card:ℝ) := by
  have hd : 0 ≤ D N A := by unfold D; positivity
  rcases hd.eq_or_lt with h|h
  · rw [← h,div_zero]
    positivity
  rw [F_eq hA,div_le_iff₀ h,mul_comm]
  refine (sum_mul_sq_le_sq_mul_sq A (d N) (sn N k)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hd
  calc
    _ ≤ ∑ _x ∈ A, (1:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      unfold sn
      exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (Real.sin_sq_add_cos_sq _).le
    _ = _ := by simp

theorem erasure (N m : ℕ) (A : Fin m → Finset ℕ) (hA : ∀ i, A i ⊆ X N)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (B : Finset ℕ) :
    2 * (∑ i : Fin m, (∑ k ∈ B, (F N (A i) k)^2) / D N (A i)) ≤
      (N:ℝ) * (B.card:ℝ) := by
  have hsub : univ.biUnion A ⊆ X N := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact hA i hi
  have hcount : 2 * (∑ i, ((A i).card:ℝ)) ≤ (N:ℝ) := by
    have hc := card_le_card hsub
    rw [card_biUnion (fun i _ j _ h => hd i j h), X,Nat.card_Ico] at hc
    exact_mod_cast (show 2 * (∑ i, (A i).card) ≤ N by omega)
  calc
    _ ≤ 2 * ∑ i, ((A i).card:ℝ) * (B.card:ℝ) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
      rw [sum_div]
      refine (sum_le_sum (s:=B) (fun k _ => one_bin (hA i) k)).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_comm]
    _ = 2 * (∑ i, ((A i).card:ℝ)) * (B.card:ℝ) := by rw [← sum_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)

end FiniteSine
end

theorem Conjectures.Goldbach.FerrDisjointSineErasureBudget : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let d := fun x : ℕ => P x - P (N-x)
    let S := fun (w : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, w x * d x * Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ))
    ∀ m : ℕ, ∀ A : Fin m → Finset ℕ, (∀ i, A i ⊆ X) →
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) →
    let F := fun i : Fin m => S (fun x => if x ∈ A i then 1 else 0)
    let D := fun i => ∑ x ∈ A i, (d x)^2
    ∀ B : Finset ℕ, B ⊆ K →
    2 * (∑ i : Fin m, (∑ k ∈ B, (F i k)^2) / D i) ≤ (N:ℝ) * (B.card:ℝ)) := by
  intro N _ _
  dsimp only
  intro m A hA hd B _
  exact FiniteSine.erasure N m A hA hd B
end
