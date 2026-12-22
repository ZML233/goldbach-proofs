import Conjectures.Goldbach.DswStepRoughFourthMoment.FrozenZeroMain
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakMomentLink
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakTerminal

section
-- ZeroDomains
open Finset Polynomial Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def passZeroSet (K : Type) [Field K] [Fintype K] [DecidableEq K] (a H : ℕ) (ds : Multiset ℕ) :=
  (Fintype.piFinset (fun _ : Fin 4 => denA K a ds ×ˢ Mi.V K H)).filter (fun x => num4 x=0)

theorem zero_domains (ψ : K→ℂ) (f : K[X]→ℂ) (b : K→ℂ) (a H r : ℕ) (ds : Multiset ℕ) :
    (∑ x ∈ passZeroSet K a H ds, wt4 (wtA f b H ds) x*kernel ψ r (prodD x) (num4 x)) =
    ∑ x ∈ zeroSet K a H, zeroWt4 (rowweight f b H ds) x*zeroKern ψ r x := by
  classical
  let U := passZeroSet K a H ds
  let E := zeroSet K a H
  let ker (x : Rows K) := zeroKern ψ r x
  let F (x : Rows K) := wt4 (wtA f b H ds) x*ker x
  let G (x : Rows K) := zeroWt4 (rowweight f b H ds) x*ker x
  change (∑ x ∈ U, F x) = ∑ x ∈ E, G x
  have de (x : Rows K) (hx : x ∈ E) (i : Fin 4) :=
    mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)
  have du (x : Rows K) (hx : x ∈ U) (i : Fin 4) :=
    mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)
  have ru : (∑ x ∈ U ∩ E, F x) = ∑ x ∈ U, F x := by
    apply sum_subset (inter_subset_left)
    intro x hx hn
    have bad : ∃ i, (x i).2=0 := by
      by_contra! hh
      apply hn
      refine mem_inter.mpr ⟨hx,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,(mem_filter.mp hx).2⟩⟩
      intro i
      exact mem_product.mpr ⟨(mem_filter.mp (du x hx i).1).1,mem_erase.mpr ⟨hh i,(du x hx i).2⟩⟩
    obtain ⟨i,hi⟩ := bad
    have z : wt4 (wtA f b H ds) x=0 := by
      apply prod_eq_zero (mem_univ i)
      by_cases hh : i.val<2 <;> simp [pick4,wtA,hi,hh]
    simp [F,z]
  have re : (∑ x ∈ U ∩ E, G x) = ∑ x ∈ E, G x := by
    apply sum_subset (inter_subset_right)
    intro x hx hn
    have bad : ∃ i, ¬(Squarefree (x i).1 ∧ Seat6PrimitiveRow.dt (x i).1=ds) := by
      by_contra! hh
      apply hn
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,(mem_filter.mp hx).2⟩,hx⟩
      intro i
      exact mem_product.mpr ⟨mem_filter.mpr ⟨(de x hx i).1,hh i⟩,(mem_erase.mp (de x hx i).2).2⟩
    obtain ⟨i,hi⟩ := bad
    have z : zeroWt4 (rowweight f b H ds) x=0 := by
      apply prod_eq_zero (mem_univ i)
      have h : rowweight f b H ds (x i)=0 := if_neg (fun h => hi h.2)
      by_cases hh : i.val<2 <;> simp [zeroPick4,h,hh]
    simp [G,z]
  rw [←ru,←re]
  apply sum_congr rfl
  intro x hx
  apply congrArg (·*ker x)
  apply prod_congr rfl
  intro i _
  have hn := (mem_erase.mp (de x (mem_inter.mp hx).2 i).2).1
  simp [wtA,hn,pick4,zeroPick4]

end DSWWeak
end
end
