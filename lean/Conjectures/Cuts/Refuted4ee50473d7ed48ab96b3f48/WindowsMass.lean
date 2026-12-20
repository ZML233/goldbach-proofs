import Conjectures.Cuts.Refuted4ee50473d7ed48ab96b3f48.WindowsBase
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Arithmetic input: Q17.shortProgressionMoment from
Conjectures.Goldbach.AgocQuatOneSevenAllspaceOddprimeIffConjecture.Q17SelbergApplied.
This module uses its statement as an explicit hypothesis. The bound for
higher prime powers uses the interval double counting argument from
Conjectures.Goldbach.Jia1996AlmostAllShortIntervals1over20.PrimeMass.
-/

namespace Drift.Windows

open Finset
open scoped Classical

/-- Exact type of the imported estimate, including its character hypotheses. -/
def Moment : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ (r q : ℕ) [NeZero q] [NeZero (r*q)] (H X j : ℕ)
      (I : Finset ℕ) (b : ℕ → ℤ), 0 < r → 1000 ≤ X → r*q ≤ X → 1 ≤ r*H →
      r*H ≤ X / 100 → Set.InjOn b I →
      (∀ i ∈ I, IsUnit ((b i - (r:ℤ)*j : ℤ) : ZMod (r*q))) →
      (∀ i ∈ I, b i - (r:ℤ)*(H+1) ∈
        Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ)) →
      ∑ i ∈ I, ((∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t : ZMod q) = j),
        ArithmeticFunction.vonMangoldt (b i - (r:ℤ)*t).toNat) -
          (↑(r*H) : ℝ)/(r*q).totient)^2 ≤
        C * (↑(r*H) : ℝ) * X * (Real.log (4 * X + 2 : ℝ)) ^ 6

noncomputable section

def zone (X : ℕ) := Icc (X/4) (2*X-1)

def revMass (y H q j : ℕ) : ℝ :=
  ∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t : ZMod q) = j),
    ArithmeticFunction.vonMangoldt ((y:ℤ) + (H+1) - t).toNat

def MomentAt (C : ℝ) : Prop :=
  ∀ X H q j : ℕ, 1000 ≤ X → 0 < H → H ≤ X/100 → 0 < q → q ≤ X →
  ∀ I : Finset ℕ, I ⊆ zone X →
  (∀ y ∈ I, IsUnit ((y : ZMod q) + (H+1) - j)) →
    ∑ y ∈ I, (revMass y H q j - (H:ℝ) / q.totient)^2 ≤
      C * H * X * Real.log (4 * (X:ℝ) + 2)^6

theorem momentAt (hm : Moment) : ∃ C : ℝ, 0 < C ∧ MomentAt C := by
  obtain ⟨C,hC,h⟩ := hm
  refine ⟨C,hC,?_⟩
  intro X H q j hX hH hHX hq hqX I hI hunit
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : NeZero (1*q) := ⟨by omega⟩
  let b (i : ℕ) : ℤ := i + (H+1)
  have hinj : Set.InjOn b I := by
    intro i hi k hk heq
    unfold b at heq
    omega
  have hU : ∀ i ∈ I, IsUnit ((b i - (1:ℤ)*j : ℤ) : ZMod (1*q)) := by
    intro i hi
    rw [one_mul q]
    simpa [b] using hunit i hi
  have hZ : ∀ i ∈ I, b i - (1:ℤ)*(H+1) ∈
      Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ) := by
    intro i hi
    have := mem_Icc.mp (hI hi)
    unfold b
    rw [mem_Icc]
    omega
  simpa only [one_mul, Int.cast_one, Nat.cast_one, revMass, b] using
    h 1 q H X j I b (by omega) hX (by omega) (by omega) (by omega) hinj hU hZ

def extra (p : ℕ) : ℝ :=
  if p.Prime then 0 else ArithmeticFunction.vonMangoldt p

theorem extra_nn (p : ℕ) : 0 ≤ extra p := by
  unfold extra
  split
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

def excess (y H : ℕ) : ℝ := ∑ p ∈ Ioc y (y+H), extra p

theorem excess_nn (y H : ℕ) : 0 ≤ excess y H :=
  sum_nonneg fun p _ => extra_nn p

theorem total_excess (X H : ℕ) (hH : H ≤ X) :
    ∑ y ∈ zone X, excess y H ≤
    H * (Chebyshev.psi ((3*X:ℕ):ℝ) - Chebyshev.theta ((3*X:ℕ):ℝ)) := by
  let U := Ioc 0 (3*X)
  have hsum : (∑ p ∈ U, extra p) =
      Chebyshev.psi ((3*X:ℕ):ℝ) - Chebyshev.theta ((3*X:ℕ):ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    simp [extra, ite_not, U]
  have row (y : ℕ) (hy : y ∈ zone X) : excess y H =
      ∑ p ∈ U, if p ∈ Ioc y (y+H) then extra p else 0 := by
    rw [← sum_filter]
    apply sum_congr _ (by intros; rfl)
    ext p
    have := mem_Icc.mp hy
    simp only [mem_filter, U, mem_Ioc]
    omega
  have col (p : ℕ) : ((zone X).filter fun y => p ∈ Ioc y (y+H)).card ≤ H := by
    apply (card_le_card (t := Ico (p-H) p) ?_).trans
    · rw [Nat.card_Ico]
      omega
    · intro y hy
      have := mem_Ioc.mp (mem_filter.mp hy).2
      rw [mem_Ico]
      omega
  rw [← hsum, mul_sum]
  calc
    _ = ∑ y ∈ zone X, ∑ p ∈ U, if p ∈ Ioc y (y+H) then extra p else 0 := sum_congr rfl row
    _ = _ := sum_comm
    _ ≤ ∑ p ∈ U, (H:ℝ) * extra p := by
      apply sum_le_sum
      intro p _
      rw [← sum_filter]
      simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (col p) : (_:ℝ) ≤ H) (extra_nn p)

end
end Drift.Windows
