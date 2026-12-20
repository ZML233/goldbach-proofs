import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz55sBox : (by
  classical
  exact
    ∀ (I J : Finset ℕ) (p q x y : ℕ → ℝ) (f : ℕ → ℕ → ℝ),
      (∀ i ∈ I, 0 ≤ p i ∧ |x i| ≤ 1) → (∀ j ∈ J, 0 ≤ q j ∧ |y j| ≤ 1) →
      (∑ i ∈ I, p i) = 1 → (∑ j ∈ J, q j) = 1 →
      (∑ i ∈ I, ∑ j ∈ J, p i * q j * f i j * x i * y j)^4 ≤
        ∑ i ∈ I, ∑ h ∈ I, ∑ j ∈ J, ∑ k ∈ J,
          p i * p h * q j * q k * f i j * f i k * f h j * f h k) := by
  classical
  intro I J p q x y f hp hq hps hqs
  have CS : ∀ (s : Finset ℕ) (w F G : ℕ → ℝ), (∀ i ∈ s, 0 ≤ w i) →
      (∑ i ∈ s, w i * (F i * G i))^2 ≤ (∑ i ∈ s, w i * F i^2) * (∑ i ∈ s, w i * G i^2) := by
    intro s w F G hw
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      (fun i _ => le_of_eq (by ring))
  have CS2 : ∀ (s : Finset (ℕ × ℕ)) (w F G : ℕ × ℕ → ℝ), (∀ i ∈ s, 0 ≤ w i) →
      (∑ i ∈ s, w i * (F i * G i))^2 ≤ (∑ i ∈ s, w i * F i^2) * (∑ i ∈ s, w i * G i^2) := by
    intro s w F G hw
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      (fun i _ => le_of_eq (by ring))
  set u : ℕ → ℝ := fun i => ∑ j ∈ J, q j * (f i j * y j) with hu
  set G : ℕ → ℕ → ℝ := fun j k => ∑ i ∈ I, p i * (f i j * f i k) with hG
  set S : ℝ := ∑ i ∈ I, ∑ j ∈ J, p i * q j * f i j * x i * y j with hS
  set T : ℝ := ∑ i ∈ I, p i * u i ^ 2 with hT
  have hSu : S = ∑ i ∈ I, p i * (x i * u i) := by
    rw [hS]
    refine sum_congr rfl fun i _ => ?_
    simp only [hu, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hTnn : 0 ≤ T := by
    rw [hT]
    exact sum_nonneg fun i hi => mul_nonneg (hp i hi).1 (sq_nonneg _)
  have hstepA : S^2 ≤ T := by
    have h1 := CS I p x u (fun i hi => (hp i hi).1)
    rw [← hSu] at h1
    have h2 : (∑ i ∈ I, p i * x i ^ 2) ≤ 1 := by
      rw [← hps]
      refine sum_le_sum fun i hi => ?_
      have hx1 : x i ^ 2 ≤ 1 := by
        have := (hp i hi).2
        nlinarith [abs_nonneg (x i), sq_abs (x i)]
      nlinarith [(hp i hi).1]
    have h3 : (∑ i ∈ I, p i * x i ^ 2) * T ≤ 1 * T :=
      mul_le_mul_of_nonneg_right h2 hTnn
    rw [one_mul] at h3
    exact le_trans h1 (le_trans (le_of_eq rfl) h3)
  have hTexp : T = ∑ j ∈ J, ∑ k ∈ J, (q j * q k) * ((y j * y k) * G j k) := by
    have h1 : ∀ i, u i ^ 2 = ∑ j ∈ J, ∑ k ∈ J,
        (q j * (f i j * y j)) * (q k * (f i k * y k)) := by
      intro i
      rw [hu, sq, Finset.sum_mul_sum]
    rw [hT]
    simp only [h1, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [hG, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hRexp : (∑ i ∈ I, ∑ h ∈ I, ∑ j ∈ J, ∑ k ∈ J,
      p i * p h * q j * q k * f i j * f i k * f h j * f h k)
      = ∑ j ∈ J, ∑ k ∈ J, (q j * q k) * (G j k)^2 := by
    have reorder : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℝ),
        (∑ i ∈ I, ∑ h ∈ I, ∑ j ∈ J, ∑ k ∈ J, F i h j k)
          = ∑ j ∈ J, ∑ k ∈ J, ∑ i ∈ I, ∑ h ∈ I, F i h j k := by
      intro F
      calc (∑ i ∈ I, ∑ h ∈ I, ∑ j ∈ J, ∑ k ∈ J, F i h j k)
          = ∑ i ∈ I, ∑ j ∈ J, ∑ h ∈ I, ∑ k ∈ J, F i h j k :=
            sum_congr rfl fun i _ => sum_comm
        _ = ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ J, ∑ h ∈ I, F i h j k :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm
        _ = ∑ j ∈ J, ∑ i ∈ I, ∑ k ∈ J, ∑ h ∈ I, F i h j k := sum_comm
        _ = ∑ j ∈ J, ∑ k ∈ J, ∑ i ∈ I, ∑ h ∈ I, F i h j k :=
            sum_congr rfl fun j _ => sum_comm
    have hswap := reorder (fun i h j k =>
      p i * p h * q j * q k * f i j * f i k * f h j * f h k)
    rw [hswap]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [hG, sq, Finset.sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun h _ => by ring
  have hstepB : T^2 ≤ ∑ j ∈ J, ∑ k ∈ J, (q j * q k) * (G j k)^2 := by
    have hTprod : T = ∑ z ∈ J ×ˢ J,
        (q z.1 * q z.2) * ((y z.1 * y z.2) * G z.1 z.2) := by
      rw [hTexp, ← Finset.sum_product']
    have h1 := CS2 (J ×ˢ J) (fun z => q z.1 * q z.2) (fun z => y z.1 * y z.2)
      (fun z => G z.1 z.2) (fun z hz => by
        rw [mem_product] at hz
        exact mul_nonneg (hq z.1 hz.1).1 (hq z.2 hz.2).1)
    rw [← hTprod] at h1
    have h2 : (∑ z ∈ J ×ˢ J, (q z.1 * q z.2) * (y z.1 * y z.2)^2) ≤ 1 := by
      have hy : (∑ z ∈ J ×ˢ J, (q z.1 * q z.2) * (y z.1 * y z.2)^2)
          = (∑ j ∈ J, q j * y j ^ 2) * (∑ k ∈ J, q k * y k ^ 2) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        exact sum_congr rfl fun z _ => by ring
      have hle : (∑ j ∈ J, q j * y j ^ 2) ≤ 1 := by
        rw [← hqs]
        refine sum_le_sum fun j hj => ?_
        have hy1 : y j ^ 2 ≤ 1 := by
          have := (hq j hj).2
          nlinarith [abs_nonneg (y j), sq_abs (y j)]
        nlinarith [(hq j hj).1]
      have hnn : 0 ≤ (∑ j ∈ J, q j * y j ^ 2) :=
        sum_nonneg fun j hj => mul_nonneg (hq j hj).1 (sq_nonneg _)
      rw [hy]
      nlinarith [hle, hnn]
    have h3 : (∑ z ∈ J ×ˢ J, (q z.1 * q z.2) * (G z.1 z.2)^2)
        = ∑ j ∈ J, ∑ k ∈ J, (q j * q k) * (G j k)^2 := by
      rw [← Finset.sum_product']
    have hGnn : 0 ≤ ∑ z ∈ J ×ˢ J, (q z.1 * q z.2) * (G z.1 z.2)^2 := by
      refine sum_nonneg fun z hz => ?_
      rw [mem_product] at hz
      exact mul_nonneg (mul_nonneg (hq z.1 hz.1).1 (hq z.2 hz.2).1) (sq_nonneg _)
    rw [← h3]
    nlinarith [h1, h2, hGnn]
  rw [hRexp]
  have h4 : S^4 = (S^2)^2 := by ring
  rw [h4]
  have h5 : (S^2)^2 ≤ T^2 := by
    have := sq_nonneg S
    nlinarith [hstepA, this]
  exact le_trans h5 hstepB
