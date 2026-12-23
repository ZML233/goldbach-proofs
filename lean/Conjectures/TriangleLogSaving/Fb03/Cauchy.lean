import Conjectures.TriangleLogSaving.Fb03.Shift

noncomputable section
namespace Rect
open Finset
open scoped Classical BigOperators

variable {X : ℕ}

private lemma pair_moment (f : Z X → ℝ) (u v : Z X) (c : ℝ) (hc : c^2 ≤ 1) :
    (𝔼 z, (c * (f (z+u) * f (z+v)))^2) ≤ fourth f := by
  have ht (w : Z X) : (𝔼 z, f (z+w)^4) = fourth f :=
    Fintype.expect_equiv (Equiv.addRight w) _ (fun z => f z ^ 4) (fun _ => rfl)
  calc
    _ ≤ 𝔼 z, (f (z+u)^4 + f (z+v)^4) / 2 := by
      refine expect_le_expect fun z _ => ?_
      rw [mul_pow]
      refine (mul_le_of_le_one_left (sq_nonneg _) hc).trans ?_
      nlinarith only [sq_nonneg (f (z+u)^2 - f (z+v)^2)]
    _ = fourth f := by
      rw [← expect_div, expect_add_distrib, ht, ht]
      ring

private lemma pair_cs {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (f : Z X → ℝ) (c : ι → ℝ) (u v : ι → Z X) (g : ι → Z X → ℝ)
    (hc : ∀ i, c i ^ 2 ≤ 1) :
    (𝔼 i ∈ s, 𝔼 z, c i * (f (z + u i) * f (z + v i)) * g i z)^2 ≤
      fourth f * (𝔼 i ∈ s, 𝔼 z, (g i z)^2) := by
  have h := expect_mul_sq_le_sq_mul_sq (s ×ˢ (univ : Finset (Z X)))
    (fun p => c p.1 * (f (p.2 + u p.1) * f (p.2 + v p.1))) (fun p => g p.1 p.2)
  simp only [expect_product] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (expect_le hs fun i _ => pair_moment f _ _ _ (hc i))
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))

private lemma avg_sq {ι : Type} (s : Finset ι) (d : ι → ℝ) :
    (𝔼 i ∈ s, d i)^2 = 𝔼 p ∈ s ×ˢ s, d p.1 * d p.2 := by
  rw [sq, expect_mul_expect, expect_product]

private lemma swap_square {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (g : ι → Z X → κ → ℝ) :
    (𝔼 i ∈ s, 𝔼 z, (𝔼 j ∈ t, g i z j)^2) =
      𝔼 p ∈ t ×ˢ t, 𝔼 z, 𝔼 i ∈ s, g i z p.1 * g i z p.2 := by
  simp only [avg_sq]
  rw [expect_comm s univ, expect_comm (t ×ˢ t) univ]
  refine expect_congr rfl fun z _ => ?_
  rw [expect_comm]

private def last_entry (f : Z X → ℝ) (a b : ℤ) (i : ℕ) (z : Z X) (j : ℕ) :=
  f (z + (a : Z X)*j + (b : Z X)*i - (a : Z X)*b)

private def inner_sum (f : Z X → ℝ) (a b : ℤ) (i : ℕ) (z : Z X) :=
  𝔼 j ∈ range (Y X), mask X b j * f (z + (a:Z X)*j) * last_entry f a b i z j

private def middle (f : Z X → ℝ) (a b : ℤ) :=
  𝔼 i ∈ range (Y X), 𝔼 z, (inner_sum f a b i z)^2

private def twice (f : Z X → ℝ) (a b : ℤ) (p : ℕ × ℕ) (z : Z X) (i : ℕ) :=
  last_entry f a b i z p.1 * last_entry f a b i z p.2

private lemma mask_sq (X : ℕ) (a : ℤ) (i : ℕ) : (mask X a i)^2 ≤ 1 := by
  unfold mask
  split <;> norm_num

private lemma first_bound (f : Z X → ℝ) (a b : ℤ) :
    (slice f a b)^2 ≤ fourth f * middle f a b := by
  have he : slice f a b = 𝔼 i ∈ range (Y X), 𝔼 z, mask X a i *
      (f (z + 0) * f (z + (b:Z X)*i)) * inner_sum f a b i z := by
    unfold slice
    rw [expect_comm]
    refine expect_congr rfl fun i _ => expect_congr rfl fun z _ => ?_
    rw [inner_sum, mul_expect]
    refine expect_congr rfl fun j _ => ?_
    unfold last_entry
    rw [add_zero]
    ring
  rw [he]
  exact pair_cs (range (Y X)) (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
    f (mask X a) (fun _ => 0) (fun i => (b:Z X) * i) (inner_sum f a b) (mask_sq X a)

private lemma box_entry (f : Z X → ℝ) (a b : ℤ) (i u j v : ℕ) :
    (𝔼 z, twice f a b (j,v) z i * twice f a b (j,v) z u) =
      box f ((a:Z X)*((j:Z X)-v)) ((b:Z X)*((i:Z X)-u)) := by
  unfold box
  refine Fintype.expect_equiv
    (Equiv.addRight ((a:Z X)*v + (b:Z X)*u - (a:Z X)*b)) _ _ fun z => ?_
  simp only [Equiv.coe_addRight, twice, last_entry]
  ring_nf

private lemma last_square (f : Z X → ℝ) (a b : ℤ) :
    (𝔼 p ∈ range (Y X) ×ˢ range (Y X), 𝔼 z, (𝔼 i ∈ range (Y X), twice f a b p z i)^2) =
      shifted f a b := by
  rw [swap_square, expect_product, shifted]
  refine expect_congr rfl fun i _ => expect_congr rfl fun u _ => ?_
  rw [expect_comm, expect_product]
  exact expect_congr rfl fun j _ => expect_congr rfl fun v _ => box_entry f a b i u j v

private lemma second_bound (f : Z X → ℝ) (a b : ℤ) :
    (middle f a b)^2 ≤ fourth f * shifted f a b := by
  have he : middle f a b = 𝔼 p ∈ range (Y X) ×ˢ range (Y X), 𝔼 z,
      (mask X b p.1 * mask X b p.2) *
        (f (z + (a:Z X)*p.1) * f (z + (a:Z X)*p.2)) *
        (𝔼 i ∈ range (Y X), twice f a b p z i) := by
    unfold middle inner_sum
    rw [swap_square]
    refine expect_congr rfl fun p _ => expect_congr rfl fun z _ => ?_
    rw [mul_expect]
    refine expect_congr rfl fun i _ => ?_
    unfold twice
    ring
  rw [he, ← last_square]
  have hs : (range (Y X)).Nonempty := nonempty_range_iff.mpr (Nat.succ_ne_zero _)
  refine pair_cs _ (hs.product hs) f (fun p => mask X b p.1 * mask X b p.2)
    (fun p => (a:Z X)*p.1) (fun p => (a:Z X)*p.2)
    (fun p z => 𝔼 i ∈ range (Y X), twice f a b p z i) ?_
  intro p
  rw [mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg _) (mask_sq X b p.1)).trans (mask_sq X b p.2)

theorem slice_bound {X : ℕ} (f : Z X → ℝ) (a b : ℤ) :
    (slice f a b)^4 ≤ (fourth f)^3 * shifted f a b := by
  calc
    _ = ((slice f a b)^2)^2 := by ring
    _ ≤ (fourth f * middle f a b)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (first_bound f a b) _
    _ = (fourth f)^2 * (middle f a b)^2 := mul_pow _ _ _
    _ ≤ (fourth f)^2 * (fourth f * shifted f a b) :=
      mul_le_mul_of_nonneg_left (second_bound f a b) (sq_nonneg _)
    _ = _ := by ring

end Rect
end

