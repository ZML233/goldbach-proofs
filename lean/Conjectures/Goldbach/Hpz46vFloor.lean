import Mathlib

theorem Conjectures.Goldbach.Hpz46vFloor : (by
  classical
  exact
    ∀ (V : Finset ℕ) (K : ℕ → ℕ → ℚ) (f : ℕ → Bool) (c : ℚ),
      let n := (V.card : ℚ)
      let D := ∑ x ∈ V, ∑ y ∈ V, if f x = f y then K x y else 0
      0 ≤ c →
      (∀ x ∈ V, (∀ y ∈ V, 0 ≤ K x y) ∧
        (∑ y ∈ V, K x y) = 1 ∧ (∑ y ∈ V, K y x) = 1) →
      (∀ x ∈ V, ∀ z ∈ V, c ≤ n * (∑ y ∈ V, K x y * K y z)) →
      c * (n^2 - D^2) ≤ 4 * n * D) := by
  classical
  intro V K f c n D hc hK hminor
  let N (d : Bool) : ℚ := (V.filter (fun x => f x = d)).card
  let O := ∑ x ∈ V, ∑ y ∈ V, if f x = f y then 0 else K x y
  let M := ∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, if f x = f z then 0 else K x y * K y z
  have hcount (d : Bool) (w : ℚ) :
      (∑ x ∈ V, if f x = d then w else 0) = N d * w := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hn : n = N false + N true := by
    calc
      _ = ∑ _x ∈ V, (1 : ℚ) := by simp [n]
      _ = ∑ x ∈ V, (((if f x = false then 1 else 0) : ℚ) +
          (if f x = true then 1 else 0)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        cases h : f x <;> simp [h]
      _ = _ := by simp only [Finset.sum_add_distrib,hcount,mul_one]
  have hmass : O + D = n := by
    dsimp only [O,D]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ V, (1 : ℚ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.sum_add_distrib, ← (hK x hx).2.1]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : f x = f y <;> simp [h]
      _ = _ := by simp [n]
  have hrow (d : Bool) : (∑ x ∈ V, ∑ y ∈ V, if f x = d then K x y else 0) = N d := by
    calc
      _ = ∑ x ∈ V, if f x = d then (1 : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        by_cases h : f x = d <;> simp [h,(hK x hx).2.1]
      _ = _ := by simp only [hcount,mul_one]
  have hcol (d : Bool) : (∑ x ∈ V, ∑ y ∈ V, if f y = d then K x y else 0) = N d := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ y ∈ V, if f y = d then (1 : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun y hy => ?_
        by_cases h : f y = d <;> simp [h,(hK y hy).2.2]
      _ = _ := by simp only [hcount,mul_one]
  have hcross (d : Bool) : O ≤ 2 * N d := by
    calc
      _ ≤ ∑ x ∈ V, ∑ y ∈ V,
          ((if f x = d then K x y else 0) + (if f y = d then K x y else 0)) := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
        have hh := (hK x hx).1 y hy
        cases d <;> cases h₁ : f x <;> cases h₂ : f y <;>
          simp [h₁,h₂,hh,add_nonneg hh hh]
      _ = N d + N d := by simp only [Finset.sum_add_distrib,hrow,hcol]
      _ = _ := by ring
  have hquad : n^2 - D^2 ≤ 4 * N false * N true := by
    have h1 := hcross false
    have h2 := hcross true
    have hd1 : 0 ≤ D - (N false-N true) := by linarith
    have hd2 : 0 ≤ D + (N false-N true) := by linarith
    have hh := mul_nonneg hd1 hd2
    rw [hn]
    nlinarith only [hh]

  let E (x y : ℕ) := if f x = f y then K x y else 0
  have hn₀ : 0 ≤ n := by dsimp [n]; positivity
  have hm1 : (∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, E x y * K y z) = D := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y hy => ?_
    rw [← Finset.mul_sum, (hK y hy).2.1, mul_one]
  have hm2 : (∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, K x y * E y z) = D := by
    calc
      _ = ∑ y ∈ V, ∑ z ∈ V, ∑ x ∈ V, K x y * E y z := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_mul, (hK y hy).2.2, one_mul]
  have hmup : M ≤ 2*D := by
    calc
      _ ≤ ∑ x ∈ V, ∑ y ∈ V, ∑ z ∈ V, (E x y * K y z + K x y * E y z) := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
          Finset.sum_le_sum fun z hz => ?_
        have hk : 0 ≤ K x y * K y z := mul_nonneg ((hK x hx).1 y hy) ((hK y hy).1 z hz)
        cases h₁ : f x <;> cases h₂ : f y <;> cases h₃ : f z <;>
          simp [E,h₁,h₂,h₃,hk,add_nonneg hk hk]
      _ = D+D := by simp only [Finset.sum_add_distrib,hm1,hm2]
      _ = _ := by ring
  have hmn : n*M = ∑ x ∈ V, ∑ z ∈ V,
      if f x = f z then 0 else n * ∑ y ∈ V, K x y * K y z := by
    dsimp only [M]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc
      _ = ∑ y ∈ V, ∑ z ∈ V, n * (if f x = f z then 0 else K x y * K y z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
      _ = ∑ z ∈ V, ∑ y ∈ V, n * (if f x = f z then 0 else K x y * K y z) :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h : f x = f z <;> simp [h,Finset.mul_sum]
  have hrowc (x : ℕ) : (∑ z ∈ V, if f x = f z then 0 else c) = N (!(f x))*c := by
    calc
      _ = ∑ z ∈ V, if f z = !(f x) then c else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        cases hx : f x <;> cases hz : f z <;> simp [hx,hz]
      _ = _ := hcount _ _
  have htwo : (∑ x ∈ V, ∑ z ∈ V, if f x = f z then 0 else c) = 2*c*N false*N true := by
    calc
      _ = ∑ x ∈ V, N (!(f x))*c := Finset.sum_congr rfl (fun x _ => hrowc x)
      _ = ∑ x ∈ V, ((if f x = false then N true*c else 0) +
          (if f x = true then N false*c else 0)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        cases hx : f x <;> simp [hx]
      _ = N false*(N true*c) + N true*(N false*c) := by simp only [Finset.sum_add_distrib,hcount]
      _ = _ := by ring
  have hmlo : 2*c*N false*N true ≤ n*M := by
    rw [← htwo, hmn]
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun z hz => ?_
    by_cases h : f x = f z
    · simp [h]
    · simpa [h] using hminor x hx z hz
  calc
    _ ≤ c*(4*N false*N true) := mul_le_mul_of_nonneg_left hquad hc
    _ = 2*(2*c*N false*N true) := by ring
    _ ≤ 2*(n*M) := mul_le_mul_of_nonneg_left hmlo (by norm_num)
    _ ≤ 2*(n*(2*D)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmup hn₀) (by norm_num)
    _ = _ := by ring

