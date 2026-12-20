import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Interval

open Filter Finset Topology
noncomputable section
namespace ProductiveT70

def exponent (m i : ℕ) : ℕ := m * 16^i
def width (m : ℕ) : ℝ := 1 + 1/(100*(m:ℝ))
def total (m : ℕ) : ℕ := ∑ i : Fin m, exponent m i.val
def Y (m : ℕ) (L : ℝ) (i : Fin m) : ℝ := L ^ exponent m i.val
def lam (m : ℕ) (L : ℝ) (i : ℕ) : ℝ := (exponent m (i-1) : ℝ) * Real.log L
def T (m : ℕ) (L : ℝ) (i : Fin m) := ap (Y m L i) (width m * Y m L i)
def box (m : ℕ) (L : ℝ) := Fintype.piFinset (T m L)
def paramX (m X : ℕ) : ℝ := (4*2^m) * (Real.log X)^(total m) * (X:ℝ)
def allQ (X : ℕ) := ps X (1.1 * (X:ℝ))
def bandQ (X : ℕ) (v : Bool) := (allQ X).filter fun p => p % 3 = if v then 1 else 2
def mult {m : ℕ} (a : Fin m → ℕ) := ∏ i, a i
def hit (X a : ℕ) (v : Bool) :=
  (bandQ X v).filter fun q => Nat.Prime (if v then a*q-2 else a*q+2)
def score (X a : ℕ) (v : Bool) : ℝ := Real.log X * (hit X a v).card / (bandQ X v).card
def side (X a : ℕ) : ℤ := (if 0.01 ≤ score X a true then 1 else 0) -
  (if 0.01 ≤ score X a false then 1 else 0)
def bad (m X : ℕ) (v : Bool) :=
  (box m (Real.log X)).filter fun a => score X (mult a) v < 0.01
def badMult (m X : ℕ) (v : Bool) := (bad m X v).image mult
def shift (v : Bool) : ℤ := if v then -2 else 2

def marks (m : ℕ) (l : ℕ → ℝ) (i : Fin m) : Finset ℕ :=
  (Icc 1 (Nat.ceil (Real.exp (2 * l m)))).filter (fun p : ℕ =>
    Nat.Prime p ∧ Real.exp (l (i.val+1)) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (2*l (i.val+1)))

def kset (m : ℕ) (l : ℕ → ℝ) : Finset ℕ :=
  (Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Icc 1 m, l i)))).filter fun a =>
    Squarefree a ∧ a.primeFactors.card = m ∧
    ∀ i : Fin m, (a.primeFactors.filter (fun p => p ∈ marks m l i)).card = 1

def scl (m : ℕ) (l : ℕ → ℝ) : ℝ := (∑ i ∈ Icc 1 m, l i) / Real.log 2 + 3

def dom (x : ℝ) (N : ℤ) := range (Nat.floor (x + (N.natAbs : ℝ)) + 1)

def leftRow (x : ℝ) (N : ℤ) (u v : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ p ∈ dom x N, ∑ q ∈ dom x N,
    if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧
      (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * 1 else 0

def rightRow (x : ℝ) (N : ℤ) (u v : ℕ → ℝ) (a : ℕ) : ℝ :=
  rho N a * ∑ q ∈ dom x N,
    if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
       (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then (1:ℝ) else 0

def err (m : ℕ) (l : ℕ → ℝ) (x : ℝ) : ℝ :=
  scl m l * x * (Real.log x) ^ (-(3:ℝ)) * Real.log (Real.log x) +
    x * (Real.log x) ^ (-(3:ℝ))

def raw (m : ℕ) (N : ℤ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ x : ℝ in atTop, ∀ l : ℕ → ℝ,
    (m:ℝ)/2 * Real.log (Real.log x) ≤ l 1 →
    l m ≤ (Real.log x)^((1:ℝ)/1000) →
    (∀ i : ℕ, 1 ≤ i → i < m → 7*l i ≤ l (i+1)) →
    ∀ u v : ℕ → ℝ, (∀ a ∈ kset m l, 4*x^(3/4:ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
      |(∑ a ∈ kset m l, leftRow x N u v a) - ∑ a ∈ kset m l, rightRow x N u v a| ≤
        D * err m l x

def Count : Prop := (∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E →
      let F := E + 4 * C - 2 * ζ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
        let A₀ := t + 1;
        let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (4 * ϱ * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) * ι + 3) / (1 / 11 : ℝ) ^ 3);
      ∀ A : ℝ, 0 < A →
      ∀ N : ℤ, N ≠ 0 → Even N →
        ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          let L := Real.log x;
          let Ser := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
          let Sa := fun (N : ℤ) (a : ℕ) => Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1);
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let Aset := (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter inA;
              let Scl := (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3;
            ∀ W : ℝ → ℝ, (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) → (∀ s t : ℝ, s ≤ t → W s ≤ W t) →
              ∀ u v : ℕ → ℝ, (∀ a ∈ Aset, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x) →
                |(∑ a ∈ Aset, ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * W (q : ℝ) else 0) - (∑ a ∈ Aset, Sa N a * ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a) then W (q : ℝ) else 0)| ≤ C₀ * (Scl * x * L ^ (3 / 2 - C - E / 2) * Real.log L + x * L ^ (-A)))
set_option maxHeartbeats 5000000 in
lemma raw_of_count (count : Count) {m : ℕ} (hm : 100000000000 ≤ m) (b : Bool) :
    raw m (shift b) := by
  have hmR : (100000000000:ℝ) ≤ m := by exact_mod_cast hm
  have hn : shift b ≠ 0 := by cases b <;> norm_num [shift]
  have he : Even (shift b) := by cases b <;> norm_num [shift]
  specialize count (1/1000) (3/4) (1/1000000000) (1/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (1/2) 8 (by norm_num) (by norm_num)
    (by norm_num) m (by omega) (by linarith) 3 (by norm_num) (shift b) hn he
  obtain ⟨D,hD,x₀,hx₀,H⟩ := count
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop x₀,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
  intro l h1 h2 h3 u v huv
  specialize H x hx l
  have hLL : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL
  specialize H ((mul_le_mul_of_nonneg_right ?_ hLL).trans h1)
    h2 h3 (fun _ => 1) (by intro; norm_num) (by intros; exact le_rfl) u v huv
  · simp only [max_le_iff]
    have ht : min (1:ℝ) (1/2 * (1/2 * (1/1000000000 * (m:ℝ) - 1/100) -
      (8 + 4*(1/2) - 2*(3/4)))) ≤ 1 := min_le_left _ _
    exact ⟨⟨by linarith,by linarith⟩,by rw [div_le_iff₀ (by norm_num)]; linarith only [hmR, ht]⟩
  · rw [show (3/2:ℝ) - 1/2 - 8/2 = -3 by norm_num] at H
    exact H


end ProductiveT70
