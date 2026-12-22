import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedHolderFull

section
-- SharedSelectorGoal
open Finset Polynomial DSWWeak DSWStrong
namespace DSWSharedEnd
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def selectorCost (m:ℕ):ℝ := 6*(24*(m:ℝ)+1)*5^(4*m)*(max 1 m:ℕ)


def selector (ψ:K→ℂ) : Prop :=
  ∀f:K[X]→ℂ,∀b:K→ℂ,∀a H r j:ℕ,∀ds:Multiset ℕ,
   ds.sum=a → (∀p,‖f p‖≤1) → ∀Z:ℝ,0≤Z →
   (∀d∈ds,∀f₀ f₁ f₂ f₃:K[X]→ℂ,(∀p,‖f₀ p‖≤1)→(∀p,‖f₁ p‖≤1)→
    (∀p,‖f₂ p‖≤1)→(∀p,‖f₃ p‖≤1)→mixedMark ψ f₀ f₁ f₂ f₃ b a H d r j ds ≤ Z) →
   |DSWSharedReal.sample (fun x=>¬DSWSharedReal.pairwise x) ψ f b a H ds r j| ≤ selectorCost ds.card*Z
theorem sample_empty (p : Rows K → Prop) (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
   (hne:∃x,ψ x≠1) (f:K[X]→ℂ) (b:K→ℂ) (a H r j:ℕ) (ds:Multiset ℕ) (hd:ds.sum≠a) :
 DSWSharedReal.sample p ψ f b a H ds r j=0 := by
  rw [sample_selected _ ψ ha hn hne];try dsimp only
  rw [sum_eq_zero (fun x hx=> ?_)]
  · simp
  · have hh : Score5Actual.wt f b H ds x=0:=by
      by_contra hw;apply hd
      rw [←Score5Branch.active_type f b H ds x hw 0,Seat6PrimitiveRow.dt,sum_natDegree_normalizedFactors]
      exact (Mi.miff.mp (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 (0:Fin 4))).1).2
    change wt4 (rowweight f b H ds) x=0 at hh
    split_ifs <;>simp [hh]
end
end DSWSharedEnd
end
