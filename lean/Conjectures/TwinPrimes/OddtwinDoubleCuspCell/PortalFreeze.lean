import Conjectures.TwinPrimes.OddtwinDoubleCuspCell.PortalCartier
import Conjectures.TwinPrimes.OddtwinFourMarginCell.Linear

/-! From the ordered rectangle estimate to the frozen desk statement. -/
namespace FruitG1.Cartier

def Goal : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], (2:F)≠0 → ∀ {a b l e c d : ℝ},
    1/3 ≤ a → 1/3 ≤ l → a < b → l < e → b ≤ 19/40 → e ≤ 19/40 →
    3 < 5*a+2*l → c ∈ Set.Icc (0:ℝ) 1 → d ∈ Set.Icc (0:ℝ) 1 →
    form F a b l e c d

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 9200 in
theorem to_desk (g : Goal) : (
by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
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
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    ∀ (i j : ℕ), 2400 ≤ j → j ≤ i → i < 3420 →
      (5*i+2*j>3*7200) →
      ∀ c k α β : ℝ, vanish (fun κ n s h =>
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - α * pair o b - β * pair b o - k * pair o o))
) := by
  classical
  intro F _ _ h₂ q sg enc good labels wt Z y typ emp vanish model dir D box i j hj hji hi hm
  have hi₀ : (2400:ℝ) ≤ i := by exact_mod_cast hj.trans hji
  have hj₀ : (2400:ℝ) ≤ j := by exact_mod_cast hj
  have hi₁ : (i:ℝ)+1 ≤ 3420 := by exact_mod_cast (show i+1 ≤ 3420 by omega)
  have hj₁ : (j:ℝ)+1 ≤ 3420 := by exact_mod_cast (show j+1 ≤ 3420 by omega)
  have hm' : 5*(i:ℝ)+2*j>3*7200 := by exact_mod_cast hm
  have hr : ∀ c d : ℝ, c ∈ Set.Icc (0:ℝ) 1 → d ∈ Set.Icc (0:ℝ) 1 →
      form F ((i:ℝ)/7200) ((i+1:ℝ)/7200) ((j:ℝ)/7200) ((j+1:ℝ)/7200) c d := by
    intro c d hc hd
    refine g F h₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hc hd <;> linarith only [hi₀,hj₀,hi₁,hj₁,hm']
  exact OddtwinFourMarginCellProof.linear F i j hr

end FruitG1.Cartier
