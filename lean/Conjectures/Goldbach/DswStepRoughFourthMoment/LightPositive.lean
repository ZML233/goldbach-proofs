import Conjectures.Goldbach.DswStepRoughFourthMoment.MarkerRef
import Mathlib.RingTheory.RootsOfUnity.Complex
import Conjectures.Goldbach.DswStepRoughFourthMoment.WeakElementary

section
-- LightPositive
open Finset
namespace Score5Markers
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]



theorem actual_tensor_law (w : ι→ℂ) (hw : ∀p, ‖w p‖≤1) :
   ∃ (prob : (ι→Fin 9)→ℝ) (mark:(ι→Fin 9)→ι→ℂ),
     (∀ x,0≤prob x) ∧ (∑x,prob x)=1 ∧ (∀ x p,‖mark x p‖=5) ∧
     ∀ S:Fin 4→Finset ι,
       (∑ x, (prob x:ℂ)*(∏ i:Fin 4, ∏ p ∈ S i, mark x p)) =
       ∏ p, if multiplicity S p=0 then 1 else if multiplicity S p=1 then w p else 0 := by
  classical
  let z := Complex.exp (2*Real.pi*Complex.I / 9)
  have hz : IsPrimitiveRoot z 9 := Complex.isPrimitiveRoot_exp 9 (by decide)
  let m (p:ι) (k:ℕ) : ℂ := if k=1 then w p else 0
  have exist (p:ι) := Score5Ref.DswRowMomentSeparation 4 (m p) z (by decide) hz
    (fun k _ => by by_cases h:k=1 <;> simp [m,h,hw])
  choose d dsum dpos dm using exist
  let μf (p:ι) (t:Fin 9) := d p t
  let W (x:ι→Fin 9) : ℝ := ∏ p, μf p (x p)
  let M (x:ι→Fin 9) (p:ι) : ℂ := 5*z^(x p).val
  have pos (p:ι) (t:Fin 9) : 0≤μf p t := by
    exact le_trans (by norm_num) (dpos p _ (mem_range.mpr t.isLt))
  have un (p:ι) : ∑t,μf p t=1 := by
    simpa only [μf,Fin.sum_univ_eq_sum_range] using dsum p
  refine ⟨W,M,fun x=>prod_nonneg (fun p _=>pos p (x p)),?_,?_,?_⟩
  · unfold W
    rw [←Fintype.prod_sum (κ := fun _ : ι => Fin 9) μf]
    simp only [un,prod_const_one]
  · intro x p
    simp [M,norm_mul,norm_pow,hz.norm'_eq_one (by decide)]
  · intro S
    have hm (p:ι) (k:ℕ) (hk:k≤4) :
        (∑ t:Fin 9,(μf p t:ℂ)*(5*z^t.val)^k) =
         if k=0 then 1 else if k=1 then w p else 0 := by
      by_cases h0:k=0
      · subst k
        simp only [pow_zero,mul_one,←Complex.ofReal_sum,un,Complex.ofReal_one]; simp
      · have dk := dm p k (mem_Icc.mpr ⟨by omega,hk⟩)
        rw [if_neg h0]
        change (∑ t:Fin 9, (d p t:ℂ)*(5*z^(t:ℕ))^k) = _
        rw [Fin.sum_univ_eq_sum_range (fun t:ℕ=>(d p t:ℂ)*(5*z^t)^k) 9]
        exact dk
    simpa only [W,M,Complex.ofReal_prod] using
      four_row_tensor S (fun (p:ι) (t:Fin 9) => (μf p t:ℂ)) (fun _ (t:Fin 9)=>5*z^t.val) w hm
end
end Score5Markers
end
