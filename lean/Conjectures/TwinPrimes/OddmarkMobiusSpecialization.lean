import Mathlib
import Conjectures.TwinPrimes.OddmarkZeroMark

open Polynomial Finset

theorem Conjectures.TwinPrimes.OddmarkMobiusSpecialization : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let gamma : ℕ → ℕ → Polynomial F → ℝ := fun N d Y =>
        ∑ C : Fin (N - d) → F, if mkM (N - d) C ∣ Y then (mu (mkM (N - d) C) : ℝ) else 0
(∀ (N m d : ℕ) (g a : Polynomial F),
        2 ≤ m → m ≤ N → d < m →
        g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes : ℝ := ∑ Y : Fin N → F, if g ∣ mkM N Y - a then gamma N d (mkM N Y) else 0
        let totCop : ℝ := ∑ Y : Fin N → F, if IsCoprime (mkM N Y) g then gamma N d (mkM N Y) else 0
        let C1 : ℝ := ((∑ j ∈ Finset.range (d + 1),
            (-1 : ℤ) ^ (d - j) * m.choose j * (N - d + j + m - 2).choose (2 * m - 2)) -
          (if d = m - 1 then ((N - 1).choose (m - 1) : ℤ) else 0) : ℤ)
        let C2 : ℝ := (((m - 1).choose d * (N + m - 2).choose (2 * m - 3) : ℕ) : ℝ)
        |atRes - totCop / phi| ≤
          2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2)) →
      (∀ (N m : ℕ) (g a : Polynomial F),
        2 ≤ m → m ≤ N → g.Monic → Squarefree g → g.natDegree = m → IsCoprime a g →
        let phi : ℝ := ((Finset.univ : Finset (Fin m → F)).filter
          (fun r => IsCoprime (mkV m r) g)).card
        let atRes : ℝ := ∑ Y : Fin N → F, if g ∣ mkM N Y - a then (mu (mkM N Y) : ℝ) else 0
        let totCop : ℝ := ∑ Y : Fin N → F, if IsCoprime (mkM N Y) g then (mu (mkM N Y) : ℝ) else 0
        let C1 : ℝ := ((N + m - 2).choose (2 * m - 2) : ℝ)
        let C2 : ℝ := ((N + m - 2).choose (2 * m - 3) : ℝ)
        |atRes - totCop / phi| ≤ 2 * (C1 + C2 * Real.sqrt q) * q ^ (((N - m : ℕ) : ℝ) / 2))) := by
  classical
  intro F _ _ ho q mkV mkM mu gamma H N m g a hm hmN hg hs hd ha
  have hh := H N m 0 g a hm hmN (by omega) hg hs hd ha
  have hz (y : Fin N → F) : gamma N 0 (mkM _ y) = (mu (mkM _ y) : ℝ) :=
    Conjectures.TwinPrimes.OddmarkZeroMark F ho N (mkM _ y)
      (OddMonic15.spec y).1 (OddMonic15.spec y).2
  have hn : 0 ≠ m-1 := by omega
  simpa only [hz,Nat.zero_add,Nat.sub_zero,Nat.add_zero,hn,ite_false,sub_zero,
    Nat.choose_zero_right,one_mul,pow_zero,Finset.sum_range_one,Nat.cast_one,
    Nat.cast_mul,Int.cast_natCast] using hh
