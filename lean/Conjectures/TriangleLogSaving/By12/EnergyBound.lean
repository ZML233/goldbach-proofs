import Conjectures.TriangleLogSaving.By12.Layout

noncomputable section
namespace BY
open scoped Classical
open Finset

variable {n m : ℕ}

private theorem energy_primes (x : Pick (Q n) m) :
    (mulPick x).primeFactors = univ.image (fun i => (x i).val) := by
  have hi : Function.Injective (fun i => (x i).val) :=
    Subtype.val_injective.comp x.injective
  have h : mulPick x = ∏ p ∈ univ.image (fun i => (x i).val), p := by
    rw [prod_image hi.injOn]
    rfl
  rw [h]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
  exact (mem_filter.mp (mem_filter.mp (x i).property).1).2.2.1

private theorem energy_support (x : Pick (Q n) m) : mulPick x ∈ sf (n^m) := by
  have ho : Odd (mulPick x) := by
    refine prod_induction (fun i => (x i).val) Odd (fun _ _ => Odd.mul) odd_one ?_
    exact fun i _ => (mem_filter.mp (mem_filter.mp (x i).property).1).2.2.2.1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ho.pos, ?_⟩, ho, ?_⟩
  · have h : ∀ i : Fin m, (x i).val ≤ n :=
      fun i => (mem_range.mp (mem_filter.mp (mem_filter.mp (x i).property).1).1).le
    simpa only [mulPick, card_univ, Fintype.card_fin] using
      prod_le_pow_card univ (fun i => (x i).val) n (fun i _ => h i)
  · have hi : Function.Injective (fun i => (x i).val) :=
      Subtype.val_injective.comp x.injective
    have hs := Nat.squarefree_prod_primeFactors (mulPick x)
    rw [energy_primes, prod_image hi.injOn] at hs
    exact hs

private theorem energy_fiber (n m b : ℕ) :
    (univ.filter fun x : Pick (Q n) m => mulPick x = b).card ≤ m.factorial := by
  let S := univ.filter fun x : Pick (Q n) m => mulPick x = b
  change S.card ≤ m.factorial
  rcases S.eq_empty_or_nonempty with hS | ⟨y, hy⟩
  · rw [hS, card_empty]
    exact Nat.zero_le _
  have hc : b.primeFactors.card = m := by
    have hi : Function.Injective (fun i => (y i).val) :=
      Subtype.val_injective.comp y.injective
    rw [← (mem_filter.mp hy).2, energy_primes, card_image_of_injective _ hi,
      card_univ, Fintype.card_fin]
  let e : ↥S → (Fin m ↪ ↥b.primeFactors) := fun x =>
    ⟨fun i => ⟨(x.val i).val, by
       rw [← (mem_filter.mp x.property).2, energy_primes]
       exact mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩,
     fun _ _ h => x.val.injective (Subtype.ext (congrArg (fun p : ↥b.primeFactors => p.val) h))⟩
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact Subtype.ext (congrArg (fun u : Fin m ↪ ↥b.primeFactors => (u i).val) h)
  simpa only [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin, hc,
    Nat.descFactorial_self] using Fintype.card_le_of_injective e he

private theorem energy_maps : ∀ x ∈ (univ : Finset (Pick (Q n) m)),
    mulPick x ∈ sf (n^m) := fun x _ => energy_support x

private def energy_z (f : Pick (Q n) m → ℝ) (a : ℕ) :=
  ∑ x : Pick (Q n) m with mulPick x = a, f x

private theorem energy_coeff (f : Pick (Q n) m → ℝ) (hf : bounded f) :
    (∑ a ∈ sf (n^m), (energy_z f a)^2) ≤ (m.factorial:ℝ) * ((Q n).card:ℝ)^m := by
  calc
    _ ≤ ∑ a ∈ sf (n^m), ∑ x : Pick (Q n) m with mulPick x = a, (m.factorial:ℝ) := by
      refine sum_le_sum fun a _ => ?_
      let S := univ.filter fun x : Pick (Q n) m => mulPick x = a
      have h : |energy_z f a| ≤ (S.card:ℝ) := by
        apply (abs_sum_le_sum_abs f S).trans
        simpa only [nsmul_eq_mul, mul_one] using
          sum_le_card_nsmul S (fun x => |f x|) 1 (fun x _ => hf x)
      have hS : (S.card:ℝ) ≤ m.factorial := Nat.cast_le.mpr (energy_fiber n m a)
      rw [sum_const, nsmul_eq_mul, ← sq_abs, pow_two]
      exact mul_le_mul h (h.trans hS) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = ∑ _x : Pick (Q n) m, (m.factorial:ℝ) :=
      sum_fiberwise_of_maps_to energy_maps (fun _ => (m.factorial:ℝ))
    _ ≤ _ := by
      unfold Pick
      rw [sum_const, nsmul_eq_mul, mul_comm, card_univ, Fintype.card_embedding_eq,
        Fintype.card_coe, Fintype.card_fin, ← Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _))
        (Nat.cast_nonneg _)

private theorem energy_expand (f : Pick (Q n) m → ℝ) (y : Pick (Q n) m) :
    (∑ x, f x * bil x y) =
      ∑ a ∈ sf (n^m), energy_z f a * chi a (mulPick y) := by
  rw [← sum_fiberwise_of_maps_to energy_maps (fun x => f x * bil x y)]
  refine sum_congr rfl fun a _ => ?_
  rw [energy_z, sum_mul]
  exact sum_congr rfl fun x hx => by rw [bil, (mem_filter.mp hx).2]

private theorem energy_outer (T : ℕ → ℝ) (n m : ℕ) :
    (∑ y : Pick (Q n) m, (T (mulPick y))^2) ≤
      (m.factorial:ℝ) * ∑ b ∈ sf (n^m), (T b)^2 := by
  rw [← sum_fiberwise_of_maps_to (energy_maps (n := n) (m := m))
    (fun y => (T (mulPick y))^2), mul_sum]
  refine sum_le_sum fun b _ => ?_
  calc
    _ = ∑ y : Pick (Q n) m with mulPick y = b, (T b)^2 :=
      sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (energy_fiber n m b)) (sq_nonneg _)

theorem energy_bound (hs : Sieve) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n m : ℕ, 1 ≤ n →
      Energy (Q n) m (C * ((n:ℝ)^m)^(1+δ) * (m.factorial:ℝ)^2 * ((Q n).card:ℝ)^m) := by
  obtain ⟨C, hC, h⟩ := hs δ hδ
  refine ⟨C, hC, ?_⟩
  intro n m hn f hf
  have hmain := h (n^m) (Nat.one_le_pow _ _ hn) (energy_z f)
  rw [Nat.cast_pow] at hmain
  simp_rw [energy_expand f]
  let T := fun b => ∑ a ∈ sf (n^m), energy_z f a * chi a b
  have hpos : 0 ≤ C := le_trans zero_le_one hC
  calc
    _ ≤ (m.factorial:ℝ) * ∑ b ∈ sf (n^m), (T b)^2 := energy_outer T n m
    _ ≤ (m.factorial:ℝ) *
        (C * ((n:ℝ)^m)^(1+δ) * ((m.factorial:ℝ) * ((Q n).card:ℝ)^m)) :=
      mul_le_mul_of_nonneg_left (hmain.trans
        (mul_le_mul_of_nonneg_left (energy_coeff f hf) (by positivity))) (Nat.cast_nonneg _)
    _ = _ := by ring

end BY
end
