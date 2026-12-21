import Mathlib

set_option maxHeartbeats 1800000 in

theorem Conjectures.TwinPrimes.OddtwinHatCornerExpansion : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ i j : ℕ, 2400 ≤ j → j ≤ i → i < 3420 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let hat := fun (i a : ℕ) (t : ℝ) =>
      if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
    let pair := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : ℝ → ℝ) =>
      D κ n s h (Z n (box i) f) (Z n (box j) g)
    ∀ (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (c k u v : ℝ),
      let t := fun x : ℝ => x-c
      let r := fun x : ℝ => x-1/3
      let o := fun _ : ℝ => (1:ℝ)
      let D0 := pair κ n s h
      D0 t t - u * D0 o r - v * D0 r o - k * D0 o o =
        ∑ y ∈ Finset.range 2, ∑ x ∈ Finset.range 2,
          let p := ((j:ℝ)+y)/7200
          let qx := ((i:ℝ)+x)/7200
          ((p-c)*(qx-c)-v*(qx-1/3)-u*(p-1/3)-k) * D0 (hat i x) (hat j y)) := by
  classical
  intro F instF instI _ i j _ _ _ q sing enc labels wt Z y typ emp model dir D box hat pair
  intro κ n s h c k u v t r o D0
  let L {A : Type} (a b : ℝ) (f g : A → ℝ) := fun x => a * f x + b * g x
  have hZ (m : ℕ) (a b : ℝ) (f g : ℝ → ℝ) :
      Z n (box m) (L a b f g) = L a b (Z n (box m) f) (Z n (box m) g) := by
    funext w
    dsimp only [Z, L]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro U _
    split <;> ring
  have hM (a b : ℝ) (f g : Multiset ℕ → ℝ) :
      model κ n (L a b f g) = a * model κ n f + b * model κ n g := by
    dsimp only [model, L]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  have hE (a b : ℝ) (f g l : Multiset ℕ → ℝ) :
      emp κ n s h (L a b f g) l = a * emp κ n s h f l + b * emp κ n s h g l ∧
      emp κ n s h l (L a b f g) = a * emp κ n s h l f + b * emp κ n s h l g := by
    constructor <;> dsimp only [emp, L] <;>
      rw [mul_left_comm a, mul_left_comm b, ← mul_add] <;> congr 1 <;>
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
      apply Finset.sum_congr rfl <;> intro x hx <;> split <;> ring
  have hD (a b : ℝ) (f g l : Multiset ℕ → ℝ) :
      D κ n s h (L a b f g) l = a * D κ n s h f l + b * D κ n s h g l ∧
      D κ n s h l (L a b f g) = a * D κ n s h l f + b * D κ n s h l g := by
    dsimp only [D, dir]
    rw [(hE a b f g l).1, (hE a b f g l).2, hM]
    constructor <;> ring
  have hL (a b : ℝ) (f g l : ℝ → ℝ) :
      D0 (L a b f g) l = a * D0 f l + b * D0 g l := by
    dsimp only [D0, pair]
    rw [hZ]
    exact (hD _ _ _ _ _).1
  have hR (a b : ℝ) (f g l : ℝ → ℝ) :
      D0 l (L a b f g) = a * D0 l f + b * D0 l g := by
    dsimp only [D0, pair]
    rw [hZ]
    exact (hD _ _ _ _ _).2
  have interp (m : ℕ) (f : ℝ → ℝ) (hf : f = t ∨ f = r ∨ f = o) :
      f = L (f (m/7200)) (f ((m+1:ℝ)/7200)) (hat m 0) (hat m 1) := by
    funext z
    rcases hf with rfl | rfl | rfl <;> norm_num [L, t, r, o, hat] <;> ring
  have exp4 (f g : ℝ → ℝ) (hf : f = t ∨ f = r ∨ f = o) (hg : g = t ∨ g = r ∨ g = o) :
      D0 f g = ∑ y ∈ Finset.range 2, ∑ x ∈ Finset.range 2,
        g (((j:ℝ)+y)/7200) * f (((i:ℝ)+x)/7200) * D0 (hat i x) (hat j y) := by
    conv_lhs => rw [interp i f hf, interp j g hg, hL, hR, hR]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      zero_add, add_zero]
    ring
  rw [exp4 t t (Or.inl rfl) (Or.inl rfl),
      exp4 o r (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)),
      exp4 r o (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)),
      exp4 o o (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [t, o, r]
  ring
