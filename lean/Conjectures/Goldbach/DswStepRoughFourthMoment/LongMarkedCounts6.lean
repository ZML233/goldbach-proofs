import Conjectures.Goldbach.DswStepRoughFourthMoment.Seat6MarkedDivisors

section
-- LongMarkedCounts6
open Polynomial Finset
open scoped Classical
namespace Seat6Long
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem monic_multiples (P:K[X]) (hp:P.Monic) (v d:ℕ) (hd:P.natDegree=d) (hdv:d≤v) :
    ((Mi.M K v).filter (fun V=>P∣V)).card = Fintype.card K^(v-d) := by
  classical
  rw [←Mi.cardM K (v-d)]
  symm
  apply card_bij (fun u _ => P*u)
  · intro u hu;obtain ⟨hm,hdeg⟩ := Mi.miff.mp hu
    refine mem_filter.mpr ⟨Mi.miff.mpr ⟨hp.mul hm,?_⟩,⟨u,rfl⟩⟩
    rw [natDegree_mul hp.ne_zero hm.ne_zero,hd,hdeg];omega
  · intro i _ j _ h;exact mul_left_cancel₀ hp.ne_zero h
  · intro V hV;obtain ⟨hv,u,rfl⟩:=mem_filter.mp hV
    obtain ⟨hm,hdeg⟩:=Mi.miff.mp hv
    have hmu:=hp.of_mul_monic_left hm
    refine ⟨u,Mi.miff.mpr ⟨hmu,?_⟩,rfl⟩
    rw [natDegree_mul hp.ne_zero hmu.ne_zero,hd] at hdeg;omega
lemma long_budgets (H a v d:ℕ) (hv:v<H) (hHa:H≤a) (hd:a-H<d) :
    (v+(H-v)+(a-v+1-(H-v))=a+1 ∧ v+(a-v)=a) ∧
    (d≤v → v-d+(H-v)+(a-v+1-(H-v))≤H ∧ v-d+(a-v)≤H) ∧
    (v+d≤a → v+(H-v)+(a-v-d+1-(H-v))=H ∧ v+(a-v-d)≤H) := by omega
end Seat6Long
end
