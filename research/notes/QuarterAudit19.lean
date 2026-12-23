import Conjectures.Goldbach.GrhProgressionError

namespace QuarterFifth.Audit19
open Finset
noncomputable section

def psi (q a X : ℕ) : ℝ :=
  ∑ k ∈ (range (X+1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k

def scale (q X : ℕ) : ℝ :=
  Real.sqrt X * Real.log (2 * (q : ℝ) * X) ^ 2

theorem uniformAP (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |psi q a X - (X : ℝ) / q.totient| ≤ C * scale q X := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError hg
  refine ⟨C,hC,?_⟩
  intro q a X hq ha hx
  simpa only [psi, scale, mul_assoc] using h q a X hq ha hx

theorem intervalAP (hg : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ q a U V : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ U → U ≤ V →
      |(∑ k ∈ (Ioc U V).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k)
        - ((V : ℝ) - U) / q.totient| ≤ C * (scale q V + scale q U) := by
  obtain ⟨C,hC,h⟩ := uniformAP hg
  refine ⟨C,hC,?_⟩
  intro q a U V hq ha hu huv
  have split : psi q a V = psi q a U +
      ∑ k ∈ (Ioc U V).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k := by
    have he : range (V+1) = range (U+1) ∪ Ioc U V := by
      ext k
      simp only [mem_range, mem_union, mem_Ioc]
      omega
    unfold psi
    rw [he, filter_union, sum_union]
    apply disjoint_left.mpr
    intro k hk hl
    have := mem_range.mp (mem_filter.mp hk).1
    have := (mem_Ioc.mp (mem_filter.mp hl).1).1
    omega
  rw [← sub_eq_iff_eq_add'.mpr split, sub_div, sub_sub_sub_comm, mul_add]
  exact (abs_sub _ _).trans (add_le_add (h q a V hq ha (hu.trans huv)) (h q a U hq ha hu))

#print axioms uniformAP
#print axioms intervalAP
end
end QuarterFifth.Audit19
