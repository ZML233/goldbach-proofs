import Mathlib

namespace JointLoss

noncomputable section

def cost (x y : ℝ) := (x+y)*Real.log (x+y) - x*Real.log x - y*Real.log y

lemma cost_entropy {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cost x y = (x+y) * Real.binEntropy (x/(x+y)) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [cost]
  rcases hy.eq_or_lt with rfl | hy
  · simp [cost, hx.ne']
  have hxy : 0 < x + y := by positivity
  have he : 1 - x/(x+y) = y/(x+y) := by field_simp; ring
  rw [cost, Real.binEntropy, he, Real.log_inv, Real.log_inv,
    Real.log_div hx.ne' hxy.ne', Real.log_div hy.ne' hxy.ne']
  field_simp
  ring

lemma cost_add {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    cost x y + cost a b ≤ cost (x+a) (y+b) := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [cost, hx0, hy0]
  rcases (add_nonneg ha hb).eq_or_lt with k | k
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [cost, ha0, hb0]
  rw [cost_entropy hx hy, cost_entropy ha hb, cost_entropy (add_nonneg hx ha) (add_nonneg hy hb)]
  let p := x+y
  let q := a+b
  have hp : 0 < p := h
  have hq : 0 < q := k
  have hs : 0 < p + q := by positivity
  have h1 : x/p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx hp.le, (div_le_one hp).mpr (le_add_of_nonneg_right hy)⟩
  have h2 : a/q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg ha hq.le, (div_le_one hq).mpr (le_add_of_nonneg_right hb)⟩
  have hw : p/(p+q) + q/(p+q) = 1 := by rw [← add_div, div_self hs.ne']
  have hc := Real.strictConcave_binEntropy.concaveOn.2 h1 h2
    (div_nonneg hp.le hs.le) (div_nonneg hq.le hs.le) hw
  simp only [smul_eq_mul] at hc
  have he : p/(p+q)*(x/p) + q/(p+q)*(a/q) = (x+a)/(p+q) := by
    field_simp
  rw [he] at hc
  rw [show x+a+(y+b) = p+q by dsimp [p,q]; ring]
  calc
    _ = (p+q) * (p/(p+q) * Real.binEntropy (x/p) +
        q/(p+q) * Real.binEntropy (a/q)) := by
      change p * Real.binEntropy (x/p) + q * Real.binEntropy (a/q) = _
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hs.ne', ← mul_assoc, mul_div_cancel₀ _ hs.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hs.le

end
end JointLoss

open Finset JointLoss

theorem Conjectures.Goldbach.JointInformationLoss : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let W := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (m*(N-m)).Coprime 6)
    let A := fun S : Finset ℕ => ((S.filter Nat.Prime).card : ℝ)
    let B := fun S : Finset ℕ => ((S.filter (fun m => (N-m).Prime)).card : ℝ)
    let H := fun S : Finset ℕ => ((S.filter (fun m => m.Prime ∧ (N-m).Prime)).card : ℝ)
    let E := fun S : Finset ℕ => A S * B S / (S.card:ℝ)
    let L := fun S : Finset ℕ => if H S < E S then E S - H S + H S * Real.log (H S / E S) else 0
    let T := fun q r : ℕ => W.filter (fun m => m % q = r)
    let M := fun q : ℕ => ∑ r ∈ Finset.range q, E (T q r)
    let D := fun q : ℕ => ∑ r ∈ Finset.range q, L (T q r)
    ∀ S ⊆ W, ∀ U ⊆ W, Disjoint S U →
    let f := fun x : ℝ => x * Real.log x
    let J := fun x y : ℝ => f (x+y)-f x-f y
    let V := fun T : Finset ℕ => (T.card:ℝ)
    J (H S) (H U) + J (A S-H S) (A U-H U) + J (B S-H S) (B U-H U) +
      J (V S-A S-B S+H S) (V U-A U-B U+H U) ≤
      J (A S) (A U) + J (V S-A S) (V U-A U)) := by
  classical
  intro N _hN _hE W A B H _E _L _T _M _D S _hS U _hU _hdis f J V
  have counts (Y : Finset ℕ) :
      0 ≤ H Y ∧ 0 ≤ A Y-H Y ∧ 0 ≤ B Y-H Y ∧ 0 ≤ V Y-A Y-B Y+H Y := by
    let P := Y.filter Nat.Prime
    let Q := Y.filter (fun m => (N-m).Prime)
    have hH : H Y = ((P ∩ Q).card:ℝ) := by
      dsimp only [H]
      rw [filter_and]
    rw [hH]
    have h1 : ((P ∩ Q).card:ℝ) ≤ A Y := by
      exact Nat.cast_le.mpr (card_le_card (inter_subset_left (s₁ := P) (s₂ := Q)))
    have h2 : ((P ∩ Q).card:ℝ) ≤ B Y := by
      exact Nat.cast_le.mpr (card_le_card (inter_subset_right (s₁ := P) (s₂ := Q)))
    have hu : P ∪ Q ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
    have h3 : ((P ∪ Q).card:ℝ) ≤ V Y := Nat.cast_le.mpr (card_le_card hu)
    have h4 : ((P ∪ Q).card:ℝ) + (P ∩ Q).card = A Y+B Y := by
      change ((P ∪ Q).card:ℝ) + (P ∩ Q).card = (P.card:ℝ) + Q.card
      exact_mod_cast card_union_add_card_inter P Q
    exact ⟨Nat.cast_nonneg _, sub_nonneg.mpr h1, sub_nonneg.mpr h2, by linarith only [h3,h4]⟩
  obtain ⟨hs1,hs2,hs3,hs4⟩ := counts S
  obtain ⟨hu1,hu2,hu3,hu4⟩ := counts U
  have hmain := cost_add hs1 hu1 hs2 hu2
  have hrest := cost_add hs3 hu3 hs4 hu4
  rw [show H S + (A S - H S) = A S by ring, show H U + (A U - H U) = A U by ring] at hmain
  rw [show B S - H S + (V S - A S - B S + H S) = V S - A S by ring,
      show B U - H U + (V U - A U - B U + H U) = V U - A U by ring] at hrest
  rw [add_assoc (J (H S) (H U) + J (A S-H S) (A U-H U))]
  exact add_le_add hmain hrest
