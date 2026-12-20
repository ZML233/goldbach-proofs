import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpm18aGapMoments : (by
  classical
  exact
    ∀ (A B : Finset ℤ) (h : ℤ) (k : ℕ),
    let U := B ∪ B.image (fun b => b-h)
    let H := fun b : ℤ => (if b+h ∈ B then (1 : ℤ) else 0) - (if b ∈ B then 1 else 0)
    let X := (A ×ˢ U).image (fun p => p.1 + p.2)
    let D := (A ×ˢ A).image (fun p => p.2 - p.1)
    let r := fun x : ℤ => ((A.filter (fun a => x-a ∈ B)).card : ℤ)
    (∑ x ∈ X, x^k * (r (x+h) - r x)^2) =
      ∑ d ∈ D, ∑ i ∈ Finset.range (k+1), (Nat.choose k i : ℤ) *
        (∑ a ∈ A.filter (fun a => a+d ∈ A), a^i) *
        (∑ b ∈ U.filter (fun b => b-d ∈ U), b^(k-i) * H b * H (b-d))) := by
  classical
  dsimp only
  intro A B h k
  let U := B ∪ B.image (fun b => b - h)
  let H := fun b : ℤ => (if b + h ∈ B then (1 : ℤ) else 0) - (if b ∈ B then 1 else 0)
  let X := (A ×ˢ U).image (fun p => p.1 + p.2)
  let D := (A ×ˢ A).image (fun p => p.2 - p.1)
  let r := fun x : ℤ => ((A.filter (fun a => x - a ∈ B)).card : ℤ)
  have hH_zero : ∀ b : ℤ, b ∉ U → H b = 0 := by
    intro b hb
    have h1 : b ∉ B := fun hB => hb (Finset.mem_union_left _ hB)
    have h2 : b + h ∉ B := fun hBh =>
      hb (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b + h, hBh, by ring⟩))
    simp [H, h1, h2]
  have hr_diff : ∀ x : ℤ, r (x + h) - r x = ∑ a ∈ A, H (x - a) := by
    intro x
    have h1 : r (x + h) = ∑ a ∈ A, if (x - a) + h ∈ B then (1 : ℤ) else 0 := by
      simp only [r, Finset.sum_boole]
      congr 2
      ext a
      simp only [Finset.mem_filter, show x + h - a = (x - a) + h by ring]
    have h2 : r x = ∑ a ∈ A, if x - a ∈ B then (1 : ℤ) else 0 := by
      simp only [r, Finset.sum_boole]
    rw [h1, h2, ← Finset.sum_sub_distrib]
  -- Step 1: Expand LHS as triple sum over (a₁ ∈ A, a₂ ∈ A, b ∈ U) with x = a₁ + b
  have hlhs : (∑ x ∈ X, x ^ k * (r (x + h) - r x) ^ 2) =
      ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ b ∈ U, (a₁ + b) ^ k * H b * H (b - (a₂ - a₁)) := by
    have hstep1 : (∑ x ∈ X, x ^ k * (r (x + h) - r x) ^ 2) =
        ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ x ∈ X, x ^ k * H (x - a₁) * H (x - a₂) := by
      have hexp : ∀ x ∈ X, x ^ k * (r (x + h) - r x) ^ 2 =
          ∑ a₁ ∈ A, ∑ a₂ ∈ A, x ^ k * H (x - a₁) * H (x - a₂) := by
        intro x _
        rw [hr_diff x, sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a₁ _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a₂ _
        ring
      calc ∑ x ∈ X, x ^ k * (r (x + h) - r x) ^ 2
          = ∑ x ∈ X, ∑ a₁ ∈ A, ∑ a₂ ∈ A, x ^ k * H (x - a₁) * H (x - a₂) :=
            Finset.sum_congr rfl hexp
        _ = ∑ a₁ ∈ A, ∑ x ∈ X, ∑ a₂ ∈ A, x ^ k * H (x - a₁) * H (x - a₂) := Finset.sum_comm
        _ = ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ x ∈ X, x ^ k * H (x - a₁) * H (x - a₂) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hstep1]
    apply Finset.sum_congr rfl; intro a₁ ha₁
    apply Finset.sum_congr rfl; intro a₂ _
    -- Reindex x ∈ X with H (x - a₁) ≠ 0 to b = x - a₁ ∈ U
    let f : ℤ → ℤ := fun x => x ^ k * H (x - a₁) * H (x - a₂)
    have hsub : U.image (fun b => a₁ + b) ⊆ X := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨(a₁, b), Finset.mem_product.mpr ⟨ha₁, hb⟩, rfl⟩
    have hzero : ∀ x ∈ X, x ∉ U.image (fun b => a₁ + b) → f x = 0 := by
      intro x _ hnot
      have hbnot : x - a₁ ∉ U := fun hb =>
        hnot (Finset.mem_image.mpr ⟨x - a₁, hb, by ring⟩)
      simp [f, hH_zero (x - a₁) hbnot]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun b₁ _ b₂ _ h => by omega)]
    apply Finset.sum_congr rfl
    intro b _
    simp only [f, show a₁ + b - a₁ = b by ring, show a₁ + b - a₂ = b - (a₂ - a₁) by ring]
  -- Step 2: Group (a₁, a₂) ∈ A ×ˢ A by d = a₂ - a₁ ∈ D, and filter b ∈ U by b - d ∈ U
  have hgroup : (∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ b ∈ U, (a₁ + b) ^ k * H b * H (b - (a₂ - a₁))) =
      ∑ d ∈ D, ∑ a₁ ∈ A.filter (fun a => a + d ∈ A),
        ∑ b ∈ U.filter (fun b => b - d ∈ U), (a₁ + b) ^ k * H b * H (b - d) := by
    have hpair : (∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ b ∈ U, (a₁ + b) ^ k * H b * H (b - (a₂ - a₁))) =
        ∑ p ∈ A ×ˢ A, ∑ b ∈ U, (p.1 + b) ^ k * H b * H (b - (p.2 - p.1)) :=
      (Finset.sum_product (s := A) (t := A)
        (fun p => ∑ b ∈ U, (p.1 + b) ^ k * H b * H (b - (p.2 - p.1)))).symm
    rw [hpair, ← Finset.sum_fiberwise_of_maps_to
      (g := fun p : ℤ × ℤ => p.2 - p.1) (t := D)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    apply Finset.sum_congr rfl
    intro d _
    have hbij : (∑ p ∈ (A ×ˢ A).filter (fun p => p.2 - p.1 = d),
        ∑ b ∈ U, (p.1 + b) ^ k * H b * H (b - (p.2 - p.1))) =
        ∑ a₁ ∈ A.filter (fun a => a + d ∈ A),
          ∑ b ∈ U, (a₁ + b) ^ k * H b * H (b - d) := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        have hp1 := (Finset.mem_filter.mp hp).1
        have hp2 := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp1).1, ?_⟩
        rw [show p.1 + d = p.2 by omega]
        exact (Finset.mem_product.mp hp1).2
      · intro p₁ hp₁ p₂ hp₂ heq
        have hd₁ := (Finset.mem_filter.mp hp₁).2
        have hd₂ := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext heq (by omega)
      · intro a ha
        have ha1 := (Finset.mem_filter.mp ha).1
        have ha2 := (Finset.mem_filter.mp ha).2
        exact ⟨(a, a + d),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha1, ha2⟩, by ring⟩, rfl⟩
      · intro p hp
        rw [(Finset.mem_filter.mp hp).2]
    rw [hbij]
    apply Finset.sum_congr rfl
    intro a₁ _
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hnot
    have hbd : b - d ∉ U := fun h => hnot (Finset.mem_filter.mpr ⟨hb, h⟩)
    simp [hH_zero (b - d) hbd]
  -- Step 3: Expand (a₁ + b)^k by binomial theorem and factor!
  rw [hlhs, hgroup]
  apply Finset.sum_congr rfl
  intro d _
  let Ad := A.filter (fun a => a + d ∈ A)
  let Ud := U.filter (fun b => b - d ∈ U)
  calc ∑ a ∈ Ad, ∑ b ∈ Ud, (a + b) ^ k * H b * H (b - d)
      = ∑ a ∈ Ad, ∑ b ∈ Ud, ∑ i ∈ Finset.range (k + 1),
          (Nat.choose k i : ℤ) * a ^ i * (b ^ (k - i) * H b * H (b - d)) := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        rw [add_pow, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        ring
    _ = ∑ a ∈ Ad, ∑ i ∈ Finset.range (k + 1), ∑ b ∈ Ud,
          (Nat.choose k i : ℤ) * a ^ i * (b ^ (k - i) * H b * H (b - d)) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i ∈ Finset.range (k + 1), ∑ a ∈ Ad, ∑ b ∈ Ud,
          (Nat.choose k i : ℤ) * a ^ i * (b ^ (k - i) * H b * H (b - d)) :=
        Finset.sum_comm
    _ = ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℤ) *
          (∑ a ∈ Ad, a ^ i) * (∑ b ∈ Ud, b ^ (k - i) * H b * H (b - d)) := by
        apply Finset.sum_congr rfl; intro i _
        calc ∑ a ∈ Ad, ∑ b ∈ Ud, (Nat.choose k i : ℤ) * a ^ i * (b ^ (k - i) * H b * H (b - d))
            = ∑ a ∈ Ad, ((Nat.choose k i : ℤ) * a ^ i) * (∑ b ∈ Ud, b ^ (k - i) * H b * H (b - d)) :=
              Finset.sum_congr rfl (fun a _ => (Finset.mul_sum Ud _ _).symm)
          _ = (∑ a ∈ Ad, (Nat.choose k i : ℤ) * a ^ i) * (∑ b ∈ Ud, b ^ (k - i) * H b * H (b - d)) :=
              (Finset.sum_mul Ad _ _).symm
          _ = (Nat.choose k i : ℤ) * (∑ a ∈ Ad, a ^ i) * (∑ b ∈ Ud, b ^ (k - i) * H b * H (b - d)) := by
              rw [Finset.mul_sum Ad]
