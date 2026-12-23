import Conjectures.TriangleLogSaving.Jg01.Rel00
import Conjectures.TriangleLogSaving.Jg01.Rel01
import Conjectures.TriangleLogSaving.Jg01.Rel02
import Conjectures.TriangleLogSaving.Jg01.Rel03
import Conjectures.TriangleLogSaving.Jg01.Rel04
import Conjectures.TriangleLogSaving.Jg01.Rel05
import Conjectures.TriangleLogSaving.Jg01.Rel06
import Conjectures.TriangleLogSaving.Jg01.Rel07
import Conjectures.TriangleLogSaving.Jg01.Rel08
import Conjectures.TriangleLogSaving.Jg01.Rel09
import Conjectures.TriangleLogSaving.Jg01.Rel10
namespace Conjectures.TriangleLogSaving.Jg01Data
open Finset Matrix
open scoped Matrix BigOperators
private theorem check (d : Fin 11) (b : Fin 25) : slice d b.val=true := by
  fin_cases d
  · exact sum0 b
  · exact sum1 b
  · exact sum2 b
  · exact sum3 b
  · exact sum4 b
  · exact sum5 b
  · exact sum6 b
  · exact sum7 b
  · exact sum8 b
  · exact sum9 b
  · exact sum10 b
theorem rel_exact (d : Fin 11) (x : ↥D) :
    (∑ k, num d k * sign (pRow k) x.val)=depDen d * sign (depRow d) x.val := by
  have hx := (Finset.mem_sdiff.mp x.property)
  have xh := mem_range.mp hx.1
  let b : Fin 25 := ⟨x.val/7,by omega⟩
  have he : 7*b.val+x.val % 7=x.val := by dsimp [b]; omega
  have hx' := List.all_eq_true.mp (check d b) (x.val % 7) (List.mem_range.mpr (by omega))
  rw [he] at hx'
  have forbid : ¬(x.val=105 ∨ x.val=109 ∨ x.val=115 ∨ x.val=129) := by simpa using hx.2
  have e : relation d x.val=true := by
    unfold passAt at hx'
    simp only [Bool.or_eq_true,beq_iff_eq,or_assoc] at hx'
    tauto
  have hsup : (support d).toFinset ⊆ (univ:Finset (Fin 168)) := subset_univ _
  calc
    _ = ∑ k∈(support d).toFinset, num d k*sign (pRow k) x.val := by
      symm; apply sum_subset hsup; intro k _ h
      rw [zero_away d k (by simpa using h),zero_mul]
    _ = _ := by rw [List.sum_toFinset _ (nodups d)]; exact beq_iff_eq.mp e
end Conjectures.TriangleLogSaving.Jg01Data
