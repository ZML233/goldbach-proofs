import Conjectures.Goldbach.DswStepRoughFourthMoment.MarkedIntegral4
import Conjectures.Goldbach.DswStepRoughFourthMoment.Seat6MarkedDivisors
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedElementary

section
-- ShortRow4
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak Seat6PrimitiveRow

theorem inverse_prod_congr {K:Type} [Field K] [Fintype K] [DecidableEq K]
    (P B c:K[X]) (hP:IsCoprime P c) (hB:IsCoprime B c) :
    c∣invC (P*B) c - invC P c * invC B c := by
  apply (hP.mul_left hB).symm.dvd_of_dvd_mul_left
  obtain ⟨a,ha⟩:= invC_ok (hP.mul_left hB)
  obtain ⟨p,hp⟩:= invC_ok hP
  obtain ⟨b,hb⟩:= invC_ok hB
  exact ⟨a-(B*invC B c)*p-b,by linear_combination ha-(B*invC B c)*hp-hb⟩

variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem shift_phase (ψ:K→ℂ) (P B c w t:K[X]) (hP:IsCoprime P c) (hB:IsCoprime B c) :
    Mi.E ψ c (w*t*invC (P*B) c) = Mi.E ψ c (((w*invC P c) % c)*t*invC B c) := by
  obtain ⟨a,ha⟩:=inverse_prod_congr P B c hP hB
  obtain ⟨b,hb⟩:=Seat6ReducedResidue.remainder_diff (w*invC P c) c
  unfold Mi.E
  congr 3
  apply Polynomial.mod_eq_of_dvd_sub
  exact ⟨w*t*a+t*invC B c*b,by linear_combination w*t*ha+t*invC B c*hb⟩




theorem short_term (ψ:K→ℂ) (f:K[X]→ℂ) (β:K→ℂ) (a H d r:ℕ) (ds:Multiset ℕ)
    (P B c t u w:K[X]) (hP:P.Monic) (hpd:P.natDegree=d) (hB:B.Monic)
    (hBd:B.natDegree=a-d) (hc:c.Monic) (hcd:c.natDegree=r) (hd:0<d) (hH:0<H)
    (hshort:H+d≤a) (ht:t.natDegree<H) :
    term ψ f β a H r ds u c w (P*B) t =
    if Squarefree P ∧ dt P≤ds ∧ IsCoprime P c then
      W f P * term ψ (Seat6SliceWeights.mask P f) β (a-d) H r (ds-dt P)
        ((X^d*u)/P) c ((w*invC P c) % c) B t else 0 := by
  have hdt : dt (P*B)= dt P+dt B := by simp only [dt,normalizedFactors_mul hP.ne_zero hB.ne_zero,Multiset.map_add]
  have hdti : dt (P*B)=ds ↔ dt P≤ds ∧ dt B=ds-dt P := by
    rw [hdt];constructor
    · rintro rfl;exact ⟨le_add_of_nonneg_right zero_le,(add_tsub_cancel_left _ _).symm⟩
    · rintro ⟨h,h'⟩;rw [h',add_tsub_cancel_of_le h]
  have hsq : Squarefree (P*B) ↔ IsRelPrime B P ∧ Squarefree P ∧ Squarefree B := by
    rw [squarefree_mul_iff,@isRelPrime_comm _ _ P B]
  have hwt : W f (P*B)=W f P*W f B := Seat6GcdRow.common_squarefree_weight f P B hP.ne_zero hB.ne_zero
  have hmask : W (Seat6SliceWeights.mask P f) B = if IsRelPrime B P then W f B else 0 :=
    Seat6MaskContext.maskWeight P B f hB.ne_zero
  have hinfty:=short_quotient_phase ψ P B u t hP hB hpd hBd hd hH hshort ht
  unfold term
  simp only [inverse_selection _ c r hc hcd, IsCoprime.mul_left_iff, hsq,hdti,hwt,hmask,hinfty]
  by_cases p:IsCoprime P c
  · by_cases b:IsCoprime B c
    · have z:=shift_phase ψ P B c w t p b
      simp only [p,b,and_self,ite_true,z]
      by_cases rel:IsRelPrime B P <;> by_cases sp:Squarefree P <;> by_cases sb:Squarefree B <;>
        by_cases dp:dt P≤ds <;> by_cases dtb:dt B=ds-dt P <;> simp [rel,sp,sb,dp,dtb,mul_assoc]
    · simp [b,p]
  · simp [p]

end Score4DSW
end
end
