import Conjectures.Goldbach.DswStepRoughFourthMoment.PairMass4

section
-- PairCofactor4
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



theorem marked_pair_off (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hne:∃ x,ψ x≠1) (P B B':K[X]) (a H d r j k m:ℕ) (hd:d≤a) (hHa:H≤a) (hlong:a-H<d)
    (hP:P∈Mi.M K d) (hB:B∈Mi.M K (a-d)) (hB':B'∈Mi.M K (a-d)) (hk:0<k)
    (hm:(normalizedFactors (P*B)).card+(normalizedFactors (P*B')).card≤m)
    (weight:K[X]×K[X]→ℂ) (hwt:∀t s,‖weight (t,s)‖≤1) :
    let q:ℝ:=Fintype.card K
    let τ:ℕ:=(H+(a-d)+1)^((Fintype.card K)^k)*2^((H+(a-d))/k)
    ∑ p ∈ (Mi.V K H ×ˢ Mi.V K H).filter (fun p=>p.1*B'-p.2*B≠0),
      ‖weight p * pairIntegral ψ (P*B) (P*B') p.1 p.2 (X^(a-H)) r j‖ ≤
       q^(2*H)*q^r*(2*τ)*primeConstant m := by
  intro q τ
  obtain ⟨hPm,hpd⟩:=Mi.miff.mp hP
  obtain ⟨hBm,hbd⟩:=Mi.miff.mp hB
  obtain ⟨hB'm,hb'd⟩:=Mi.miff.mp hB'
  obtain ⟨F,U,V,hF,hU,hFU,hFV,hcop⟩ := Mi.factor B B' hBm
  have hV : V.Monic := hF.of_mul_monic_left (hFV ▸ hB'm)
  let b := U.natDegree
  have hdeg : F.natDegree+b=a-d := by dsimp [b];rw [←natDegree_mul hF.ne_zero hU.ne_zero,hFU,hbd]
  have hVd : V.natDegree=b := by
    have h:=natDegree_mul hF.ne_zero hV.ne_zero;rw [hFV,hb'd] at h;omega
  have eqA : P*F*U=P*B := by rw [mul_assoc,hFU]
  have eqB : P*F*V=P*B' := by rw [mul_assoc,hFV]
  have cap := factor_two_budget (P*F) U V (hPm.mul hF) hU hV
  rw [eqA,eqB] at cap
  have hFlt : b<H := by omega
  have hGd : (P*F).natDegree+b=a := by rw [natDegree_mul hPm.ne_zero hF.ne_zero,hpd];omega
  have he (p:K[X]×K[X]) : p.1*B'-p.2*B≠0 ↔ p.1*V-p.2*U≠0 := by
    rw [←hFU,←hFV,show p.1*(F*V)-p.2*(F*U)=F*(p.1*V-p.2*U) by ring,mul_ne_zero_iff]
    simp [hF.ne_zero]
  have hh:=pair_off_mass ψ ha hn hne (P*F) U V a H b r j k m (hPm.mul hF) hU hV hGd rfl hVd hHa hFlt hcop.symm hk (by rw [eqA];exact cap.trans hm) weight hwt
  rw [eqA,eqB] at hh
  simp only [he]
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (tsum_nonneg (fun _=>by positivity))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change ((H+b+1)^((Fintype.card K)^k)*2^((H+b)/k):ℕ) ≤ (τ:ℝ)
  exact_mod_cast (show (H+b+1)^((Fintype.card K)^k)*2^((H+b)/k)≤τ from
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (by omega))))
end Score4DSW
end
end
