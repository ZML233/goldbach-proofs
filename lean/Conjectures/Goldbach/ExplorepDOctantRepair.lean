import Mathlib

theorem Conjectures.Goldbach.ExplorepDOctantRepair : (by
  classical
  exact ∀ N : ℕ, Even N → 24 ≤ N →
    let P := (Finset.range N).filter fun p => 11 < p ∧ 2*p < N ∧ p.Prime ∧ (N-p).Prime
    let R := fun m : ℕ => (Finset.range m).filter fun i => i ≠ 0 ∧ i ≠ N % m
    let X := R 5
    let Y := R 7
    let Z := R 11
    let T := fun x y z : ℕ => (P.filter fun p => p % 5 = x ∧ p % 7 = y ∧ p % 11 = z).card
    let M := X.card * Y.card * Z.card
    let S := fun x y z : ℕ => if T x y z = 0 then (-1 : ℤ) else 1
    let B := fun (f : ℕ → ℕ → ℕ → ℤ) (x y z a b c : ℕ) =>
      f x y z * f a y z * f x b z * f x y c * f a b z * f a y c * f x b c * f a b c
    let K := fun (f : ℕ → ℕ → ℕ → ℤ) => ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, if B f x y z a b c < 0 then (1 : ℕ) else 0
    let G := fun (f g h : ℕ → ℕ → ℤ) (x y z : ℕ) => f x y * g y z * h z x
    let sign := fun f : ℕ → ℕ → ℤ => ∀ i j : ℕ, (f i j)^2 = 1
    ∃ f g h : ℕ → ℕ → ℤ, sign f ∧ sign g ∧ sign h ∧ M * (∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, if S x y z ≠ G f g h x y z then (1 : ℕ) else 0) ≤ K S) := by
  classical
  intro N _ _ P R X Y Z T M S B K G sign
  have hSsq : ∀ x y z : ℕ, (S x y z) ^ 2 = 1 := by
    intro x y z; dsimp only [S]; split_ifs <;> norm_num
  have hS_cases : ∀ x y z : ℕ, S x y z = 1 ∨ S x y z = -1 :=
    fun x y z => sq_eq_one_iff.mp (hSsq x y z)
  let fa : ℕ → ℕ → ℕ → ℤ := fun c x y => S x y c
  let ga : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ := fun a b c y z => S a y z * S a y c * S a b z * S a b c
  let ha : ℕ → ℕ → ℕ → ℕ → ℤ := fun b c z x => S x b z * S x b c
  let dist : ℕ → ℕ → ℕ → ℕ := fun a b c =>
    ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, if S x y z ≠ G (fa c) (ga a b c) (ha b c) x y z then 1 else 0
  have hdist_eq : ∀ a b c : ℕ,
      dist a b c = ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, if B S x y z a b c < 0 then 1 else 0 := by
    intro a b c
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    have hprod : S x y z * G (fa c) (ga a b c) (ha b c) x y z = B S x y z a b c := by
      dsimp only [G, B, fa, ga, ha]; ring
    have hiff : S x y z ≠ G (fa c) (ga a b c) (ha b c) x y z ↔ B S x y z a b c < 0 := by
      rw [← hprod]
      have hGsq : (G (fa c) (ga a b c) (ha b c) x y z) ^ 2 = 1 := by
        dsimp only [G, fa, ga, ha]
        calc _ = (S x y c) ^ 2 * (S a y z) ^ 2 * (S a y c) ^ 2 * (S a b z) ^ 2 *
                (S a b c) ^ 2 * (S x b z) ^ 2 * (S x b c) ^ 2 := by ring
          _ = 1 := by simp only [hSsq, mul_one]
      rcases hS_cases x y z with hs | hs <;> rcases sq_eq_one_iff.mp hGsq with hg | hg <;>
        rw [hs, hg] <;> norm_num
    simp only [hiff]
  have hsum_dist : ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, dist a b c = K S := by
    simp_rw [hdist_eq]
    dsimp only [K]
    let I := fun x y z a b c => if B S x y z a b c < 0 then (1 : ℕ) else 0
    change ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, I x y z a b c =
      ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, I x y z a b c
    calc ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, I x y z a b c
        = ∑ a ∈ X, ∑ b ∈ Y, ∑ x ∈ X, ∑ c ∈ Z, ∑ y ∈ Y, ∑ z ∈ Z, I x y z a b c :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a ∈ X, ∑ x ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, ∑ y ∈ Y, ∑ z ∈ Z, I x y z a b c :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ X, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, ∑ y ∈ Y, ∑ z ∈ Z, I x y z a b c :=
          Finset.sum_comm
      _ = ∑ x ∈ X, ∑ a ∈ X, ∑ b ∈ Y, ∑ y ∈ Y, ∑ c ∈ Z, ∑ z ∈ Z, I x y z a b c :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ X, ∑ a ∈ X, ∑ y ∈ Y, ∑ b ∈ Y, ∑ c ∈ Z, ∑ z ∈ Z, I x y z a b c :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, ∑ z ∈ Z, I x y z a b c :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ a ∈ X, ∑ b ∈ Y, ∑ z ∈ Z, ∑ c ∈ Z, I x y z a b c :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ a ∈ X, ∑ z ∈ Z, ∑ b ∈ Y, ∑ c ∈ Z, I x y z a b c :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, I x y z a b c :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hne_R : ∀ m : ℕ, 3 ≤ m → (R m).Nonempty := by
    intro m hm
    by_cases h1 : 1 ≠ N % m
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num, h1⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by norm_num, by omega⟩⟩
  have hMpos : 0 < M :=
    Nat.mul_pos (Nat.mul_pos (Finset.card_pos.mpr (hne_R 5 (by norm_num)))
      (Finset.card_pos.mpr (hne_R 7 (by norm_num))))
      (Finset.card_pos.mpr (hne_R 11 (by norm_num)))
  have hex : ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, M * dist a b c ≤ K S := by
    by_contra hall
    push Not at hall
    have hsum_gt : ∑ _a ∈ X, ∑ _b ∈ Y, ∑ _c ∈ Z, K S <
        ∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, M * dist a b c := by
      obtain ⟨a0, ha0⟩ := hne_R 5 (by norm_num)
      obtain ⟨b0, hb0⟩ := hne_R 7 (by norm_num)
      obtain ⟨c0, hc0⟩ := hne_R 11 (by norm_num)
      refine Finset.sum_lt_sum (fun a ha => Finset.sum_le_sum fun b hb =>
        Finset.sum_le_sum fun c hc => (hall a ha b hb c hc).le) ⟨a0, ha0, ?_⟩
      refine Finset.sum_lt_sum (fun b hb => Finset.sum_le_sum fun c hc =>
        (hall a0 ha0 b hb c hc).le) ⟨b0, hb0, ?_⟩
      exact Finset.sum_lt_sum (fun c hc => (hall a0 ha0 b0 hb0 c hc).le)
        ⟨c0, hc0, hall a0 ha0 b0 hb0 c0 hc0⟩
    have hlhs : (∑ _a ∈ X, ∑ _b ∈ Y, ∑ _c ∈ Z, K S) = M * K S := by
      simp only [Finset.sum_const, smul_eq_mul]; dsimp only [M]; ring
    have hrhs : (∑ a ∈ X, ∑ b ∈ Y, ∑ c ∈ Z, M * dist a b c) = M * K S := by
      simp_rw [← Finset.mul_sum, hsum_dist]
    rw [hlhs, hrhs] at hsum_gt
    exact lt_irrefl _ hsum_gt
  obtain ⟨a, _, b, _, c, _, hle⟩ := hex
  refine ⟨fa c, ga a b c, ha b c, ?_, ?_, ?_, hle⟩
  · intro x y; exact hSsq x y c
  · intro y z; dsimp only [ga]
    calc (S a y z * S a y c * S a b z * S a b c) ^ 2
        = (S a y z) ^ 2 * (S a y c) ^ 2 * (S a b z) ^ 2 * (S a b c) ^ 2 := by ring
      _ = 1 := by simp only [hSsq, mul_one]
  · intro z x; dsimp only [ha]
    calc (S x b z * S x b c) ^ 2 = (S x b z) ^ 2 * (S x b c) ^ 2 := by ring
      _ = 1 := by simp only [hSsq, mul_one]
