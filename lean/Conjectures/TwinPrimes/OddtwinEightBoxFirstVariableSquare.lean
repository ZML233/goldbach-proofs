import Mathlib
import Conjectures.TwinPrimes.OddtwinBoxWeightExtension
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch
import Conjectures.TwinPrimes.OddtwinBoxBasePeeling
import Conjectures.TwinPrimes.OddtwinBoxCrossPeeling

private lemma four_peeling_bounds {p q r u v t ε : ℝ}
    (h₁ : |p - q| ≤ ε / 4)
    (h₂ : |q - r| ≤ ε / 4)
    (h₃ : |u - v| ≤ ε / 4)
    (h₄ : |r - t - (u - v)| ≤ ε / 4) : |p - t| ≤ ε := by
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith

set_option maxHeartbeats 1200000 in
theorem Conjectures.TwinPrimes.OddtwinEightBoxFirstVariableSquare : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    let R := min ((1-2*e)/6) (199/100*dY)
    let dX := min l (1-2*e-2*R) - 1/10000
    let refl := 17 ≤ 50*l ∧ 0 < 2*a+3*l-2 ∧ 0 < 4*a+3*l-3 ∧ 0 < 9*a+2*l-5 ∧ 0 < 1-3*b+2*l
    ¬ (e ≤ dY ∨ refl) →
    ∀ lam : ℝ → ℕ → ℕ → ℝ, (∀ κ n, lam κ n 0 = 1) →
    (∀ κ n j, 0 ≤ lam κ n j ∧ lam κ n j ≤ 1) →
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let minGe := fun (n : ℕ) (d : ℝ) (f : Multiset ℕ → ℝ) (m : Multiset ℕ) =>
      if ∀ x ∈ m, d * (n:ℝ) < (x:ℝ) then f m else 0
    let mass := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) => ∑ x ∈ U, wt n m x
    let valid := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Ico l e
    let sq := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∑ V : Finset ↥(labels m),
        if Disjoint V U ∧ mass n m V ≤ R/2 then
          (-1:ℝ)^V.card * lam κ n (∑ x ∈ V, x.1.1) else 0)^2
    let T := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) =>
      ∑ U : Finset ↥(labels m), if valid n m U then
        (mass n m U-c) * (-1:ℝ)^Uᶜ.card * sq κ n m U else 0
    let X := fun n : ℕ => Zc n c (Set.Ico a b)
    let Y := fun n : ℕ => minGe n dY (Zc n c (Set.Ico l e))
    let raw := fun (n : ℕ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m), if mass n m S ∈ Set.Ico a b then
        (mass n m S-c) * (-1:ℝ)^S.card else 0
    let changed := fun (n : ℕ) (m : Multiset ℕ) => X n m - w * raw n m
    let cut := fun n : ℕ => minGe n dX (changed n)
    vanish (fun κ n s h => emp κ n s h (X n) (Y n) - emp κ n s h (cut n) (T κ n))) := by
  classical
  intro F _ _ h2 knots i j hi hj a b l e c dY R dX refl hcase lam h0 hL w hw hw1
    q sing enc good labels wt Z Zc y typ emp vanish minGe mass valid sq T X Y raw changed cut
  let T0 := fun (n : ℕ) (m : Multiset ℕ) =>
    ∑ U : Finset ↥(labels m), if valid n m U then
      (mass n m U-c) * (-1:ℝ)^Uᶜ.card else 0
  have v0 : vanish (fun κ n s h => emp κ n s h (X n) (Y n) - emp κ n s h (X n) (T κ n)) :=
    Conjectures.TwinPrimes.OddtwinBoxWeightExtension F h2 i j hi hj hcase lam h0 hL
  have v1 : vanish (fun κ n s h => emp κ n s h (X n) (T κ n) - emp κ n s h (changed n) (T κ n)) :=
    Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch F h2 i j hi hj hcase lam h0 hL w hw hw1
  have v2 : vanish (fun κ n s h => emp κ n s h (changed n) (T0 n) - emp κ n s h (cut n) (T0 n)) :=
    Conjectures.TwinPrimes.OddtwinBoxBasePeeling F h2 i j hi hj hcase w hw hw1
  have v3 : vanish (fun κ n s h => emp κ n s h (changed n) (T κ n) - emp κ n s h (cut n) (T κ n) - (emp κ n s h (changed n) (T0 n) - emp κ n s h (cut n) (T0 n))) :=
    Conjectures.TwinPrimes.OddtwinBoxCrossPeeling F h2 i j hi hj hcase lam h0 hL w hw hw1
  intro ε hε
  have he : 0 < ε / 4 := by positivity
  obtain ⟨k₁, h₁, b₁⟩ := v0 (ε/4) he
  obtain ⟨k₂, h₂, b₂⟩ := v1 (ε/4) he
  obtain ⟨k₃, h₃, b₃⟩ := v2 (ε/4) he
  obtain ⟨k₄, h₄, b₄⟩ := v3 (ε/4) he
  refine ⟨min (min k₁ k₂) (min k₃ k₄), by positivity, fun κ hκ hk => ?_⟩
  simp only [le_min_iff] at hk
  filter_upwards [b₁ κ hκ hk.1.1, b₂ κ hκ hk.1.2, b₃ κ hκ hk.2.1, b₄ κ hκ hk.2.2]
    with n H₁ H₂ H₃ H₄
  intro s h hg
  exact four_peeling_bounds (H₁ s h hg) (H₂ s h hg) (H₃ s h hg) (H₄ s h hg)
