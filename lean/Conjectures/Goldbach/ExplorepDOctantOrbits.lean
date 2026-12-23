import Mathlib

private lemma sum_pair_eq_two_mul (U : Finset ℕ) (g : ℕ → ℕ → ℕ)
    (hdiag : ∀ u ∈ U, g u u = 0) (hsym : ∀ u ∈ U, ∀ v ∈ U, g u v = g v u) :
    (∑ u ∈ U, ∑ v ∈ U, g u v) = 2 * (∑ u ∈ U, ∑ v ∈ U, if u < v then g u v else 0) := by
  have hsplit : (∑ u ∈ U, ∑ v ∈ U, g u v) =
      (∑ u ∈ U, ∑ v ∈ U, if u < v then g u v else 0) +
      (∑ u ∈ U, ∑ v ∈ U, if v < u then g u v else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · rw [if_pos hlt, if_neg (not_lt.mpr hlt.le), add_zero]
    · rw [if_neg (lt_irrefl _), add_zero, hdiag u hu]
    · rw [if_neg (not_lt.mpr hgt.le), if_pos hgt, zero_add]
  have heq : (∑ u ∈ U, ∑ v ∈ U, if v < u then g u v else 0) =
      ∑ u ∈ U, ∑ v ∈ U, if u < v then g u v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    by_cases h : u < v
    · rw [if_pos h, if_pos h, hsym v hv u hu]
    · rw [if_neg h, if_neg h]
  rw [hsplit, heq, two_mul]

private lemma eight_dvd_octant_sum (X Y Z : Finset ℕ) (f : ℕ → ℕ → ℕ → ℤ) :
    let B := fun (x y z a b c : ℕ) =>
      f x y z * f a y z * f x b z * f x y c * f a b z * f a y c * f x b c * f a b c
    8 ∣ ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z,
      if B x y z a b c < 0 then (1 : ℕ) else 0 := by
  intro B
  let I : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
    fun x a y b z c => if B x y z a b c < 0 then 1 else 0
  have hreorder :
      (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, I x a y b z c) =
      ∑ x ∈ X, ∑ a ∈ X, ∑ y ∈ Y, ∑ b ∈ Y, ∑ z ∈ Z, ∑ c ∈ Z, I x a y b z c := by
    refine Finset.sum_congr rfl fun x _ => ?_
    trans ∑ y ∈ Y, ∑ a ∈ X, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, I x a y b z c
    · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
  rw [hreorder]
  have hdiag_z : ∀ x a y b z, I x a y b z z = 0 := by
    intro x a y b z
    dsimp only [I, B]
    have hnn : 0 ≤ f x y z * f a y z * f x b z * f x y z * f a b z * f a y z * f x b z * f a b z := by
      have heq : f x y z * f a y z * f x b z * f x y z * f a b z * f a y z * f x b z * f a b z =
          (f x y z * f a y z * f x b z * f a b z) ^ 2 := by ring
      rw [heq]; exact sq_nonneg _
    rw [if_neg (not_lt.mpr hnn)]
  have hdiag_y : ∀ x a y z c, I x a y y z c = 0 := by
    intro x a y z c
    dsimp only [I, B]
    have hnn : 0 ≤ f x y z * f a y z * f x y z * f x y c * f a y z * f a y c * f x y c * f a y c := by
      have heq : f x y z * f a y z * f x y z * f x y c * f a y z * f a y c * f x y c * f a y c =
          (f x y z * f a y z * f x y c * f a y c) ^ 2 := by ring
      rw [heq]; exact sq_nonneg _
    rw [if_neg (not_lt.mpr hnn)]
  have hdiag_x : ∀ x y b z c, I x x y b z c = 0 := by
    intro x y b z c
    dsimp only [I, B]
    have hnn : 0 ≤ f x y z * f x y z * f x b z * f x y c * f x b z * f x y c * f x b c * f x b c := by
      have heq : f x y z * f x y z * f x b z * f x y c * f x b z * f x y c * f x b c * f x b c =
          (f x y z * f x b z * f x y c * f x b c) ^ 2 := by ring
      rw [heq]; exact sq_nonneg _
    rw [if_neg (not_lt.mpr hnn)]
  have hsym_z : ∀ x a y b z c, I x a y b z c = I x a y b c z := by
    intro x a y b z c; dsimp only [I, B]; congr 1; ring_nf
  have hsym_y : ∀ x a y b z c, I x a y b z c = I x a b y z c := by
    intro x a y b z c; dsimp only [I, B]; congr 1; ring_nf
  have hsym_x : ∀ x a y b z c, I x a y b z c = I a x y b z c := by
    intro x a y b z c; dsimp only [I, B]; congr 1; ring_nf
  let G1 : ℕ → ℕ → ℕ → ℕ → ℕ :=
    fun x a y b => ∑ z ∈ Z, ∑ c ∈ Z, if z < c then I x a y b z c else 0
  have hstep1 : ∀ x a y b, (∑ z ∈ Z, ∑ c ∈ Z, I x a y b z c) = 2 * G1 x a y b := fun x a y b =>
    sum_pair_eq_two_mul Z (fun z c => I x a y b z c) (fun z _ => hdiag_z x a y b z)
      (fun z _ c _ => hsym_z x a y b z c)
  simp_rw [hstep1, ← Finset.mul_sum]
  let G2 : ℕ → ℕ → ℕ :=
    fun x a => ∑ y ∈ Y, ∑ b ∈ Y, if y < b then G1 x a y b else 0
  have hstep2 : ∀ x a, (∑ y ∈ Y, ∑ b ∈ Y, G1 x a y b) = 2 * G2 x a := by
    intro x a
    refine sum_pair_eq_two_mul Y (fun y b => G1 x a y b) ?_ ?_
    · intro y _
      dsimp only [G1]
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun c _ => ?_
      rw [hdiag_y x a y z c, ite_self]
    · intro y _ b _
      dsimp only [G1]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hsym_y x a y b z c]
  simp_rw [hstep2, ← Finset.mul_sum]
  let G3 : ℕ := ∑ x ∈ X, ∑ a ∈ X, if x < a then G2 x a else 0
  have hstep3 : (∑ x ∈ X, ∑ a ∈ X, G2 x a) = 2 * G3 := by
    refine sum_pair_eq_two_mul X G2 ?_ ?_
    · intro x _
      dsimp only [G2, G1]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs
      · refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun c _ => ?_
        rw [hdiag_x x y b z c, ite_self]
      · rfl
    · intro x _ a _
      dsimp only [G2, G1]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hsym_x x a y b z c]
      · rfl
  rw [hstep3]
  exact ⟨G3, by ring⟩

theorem Conjectures.Goldbach.ExplorepDOctantOrbits : (by
  classical
  exact ∀ N : ℕ, Even N → 24 ≤ N →
    let P := (Finset.range N).filter fun p => 11 < p ∧ 2*p < N ∧ p.Prime ∧ (N-p).Prime
    let R := fun m : ℕ => (Finset.range m).filter fun i => i ≠ 0 ∧ i ≠ N % m
    let X := R 5
    let Y := R 7
    let Z := R 11
    let T := fun x y z : ℕ => (P.filter fun p => p % 5 = x ∧ p % 7 = y ∧ p % 11 = z).card
    let S := fun x y z : ℕ => if T x y z = 0 then (-1 : ℤ) else 1
    let B := fun (f : ℕ → ℕ → ℕ → ℤ) (x y z a b c : ℕ) =>
      f x y z * f a y z * f x b z * f x y c * f a b z * f a y c * f x b c * f a b c
    let K := fun (f : ℕ → ℕ → ℕ → ℤ) => ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, if B f x y z a b c < 0 then (1 : ℕ) else 0
    8 ∣ K S) := by
  classical
  intro N _hEven _hN P R X Y Z T S B K
  exact eight_dvd_octant_sum X Y Z S
