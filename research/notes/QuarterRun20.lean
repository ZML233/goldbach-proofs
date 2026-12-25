import Conjectures.Goldbach.GrhProgressionError

namespace QuarterFifth.Run20
open Finset
noncomputable section

def psi (q a X : ℕ) : ℝ :=
  ∑ k ∈ (range (X+1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k

def scale (q X : ℕ) : ℝ :=
  Real.sqrt X * Real.log (2 * (q : ℝ) * X) ^ 2

/-- If a progression contains only prime-power error mass, cap its interval length. -/
theorem runCap (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a U V : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ U → U ≤ V →
      ∀ B : ℝ, psi q a V - psi q a U ≤ B →
      (V : ℝ) - U ≤ (B + C*(scale q V + scale q U)) * q.totient := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError hg
  refine ⟨C,hC,?_⟩
  intro q a U V hq ha hu huv B hb
  have aux (X : ℕ) (hx : 2 ≤ X) :
      |psi q a X - (X : ℝ) / q.totient| ≤ C * scale q X := by
    simpa only [psi, scale, mul_assoc] using h q a X hq ha hx
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (div_le_iff₀ hp).mp
  rw [sub_div]
  linarith [(abs_le.mp (aux V (hu.trans huv))).1, (abs_le.mp (aux U hu)).2]

/-- Count changed positions once, even if an interval cover overlaps. -/
theorem coverCost (I J : Finset ℕ) (F : ℕ → ℝ) (R : ℕ → Finset ℕ)
    (hf : ∀ i ∈ I, 0 ≤ F i) (hit : ∀ i ∈ I, ∃ j ∈ J, i ∈ R j)
    (B : ℕ → ℝ) (cap : ∀ j ∈ J, ∑ i ∈ I with i ∈ R j, F i ≤ B j) :
    ∑ i ∈ I, F i ≤ ∑ j ∈ J, B j := by
  apply le_trans _ (sum_le_sum cap)
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  obtain ⟨j,hj,hij⟩ := hit i hi
  have h := single_le_sum (s := J) (f := fun k => if i ∈ R k then F i else 0)
    (fun k _ => by split; exact hf i hi; exact le_rfl) hj
  simpa [hij] using h

#print axioms runCap
#print axioms coverCost
end
end QuarterFifth.Run20
