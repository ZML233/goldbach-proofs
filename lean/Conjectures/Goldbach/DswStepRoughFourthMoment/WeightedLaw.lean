import Conjectures.Goldbach.DswStepRoughFourthMoment.LightPositive
import Conjectures.Goldbach.DswStepRoughFourthMoment.PrimePool

section
-- WeightedLaw
open Finset Score5Markers
namespace Score5Pool
noncomputable section
open scoped Classical
variable {α:Type} [Fintype α] [DecidableEq α]
def rowProd (S:Fin 4→Finset α) (w:α→ℂ) := ∏ i:Fin 4,∏p∈S i,w p
theorem rowProd_mul (S:Fin 4→Finset α) (u v:α→ℂ) :
    rowProd S (fun p=>u p*v p)=rowProd S u*rowProd S v := by
  simp only [rowProd,prod_mul_distrib]


theorem positive_law {C:ℝ} (hC:0<C) (w:α→ℂ) (hw:∀p,‖w p‖≤C) :
   ∃ (μ:(α→Fin 9)→ℝ) (G:(α→Fin 9)→α→ℂ),
     (∀ x,0≤μ x) ∧ (∑x,μ x)=1 ∧ (∀ x p,‖G x p‖≤5*C) ∧
     ∀S:Fin 4→Finset α, (∑ x,(μ x:ℂ)*rowProd S (G x)) =
        if distinctRows S then rowProd S w else 0 := by
  let v (p:α) : ℂ := w p/(C:ℂ)
  have hv (p) : ‖v p‖≤1 := by
    change ‖w p/(C:ℂ)‖≤1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,div_le_one hC]
    exact hw p
  obtain ⟨μ,M,hpos,hs,hn,he⟩ := actual_tensor_law v hv
  let c : α→ℂ := fun _=>C
  refine ⟨μ,fun x p=>c p*M x p,hpos,hs,?_,?_⟩
  · intro x p;rw [norm_mul,hn];simp [c,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,mul_comm]
  · intro S
    simp_rw [rowProd_mul S c]
    calc
      (∑x, (μ x:ℂ)*(rowProd S c*rowProd S (M x))) =
          rowProd S c*∑x,(μ x:ℂ)*rowProd S (M x) := by
             rw [mul_sum];apply sum_congr rfl;intro x _;ring
      _ = _ := by
        change rowProd S c * (∑x,(μ x:ℂ)*(∏i:Fin 4,∏p∈S i,M x p))=_
        rw [he S,exact_selector]
        by_cases hd:distinctRows S
        · simp only [hd,ite_true]
          change rowProd S c*rowProd S v = rowProd S w
          rw [←rowProd_mul]
          have hvw : (fun p => c p*v p)=w := by
            funext p;dsimp [c,v];field_simp [show (C:ℂ)≠0 by exact_mod_cast hC.ne']
          rw [hvw]
        · simp [hd]
end
end Score5Pool
end
