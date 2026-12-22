import Conjectures.Goldbach.DswStepRoughFourthMoment.CoprimeCost3
import Conjectures.Goldbach.DswStepRoughFourthMoment.TotalCoprimeRows

section
-- CoprimeDone
open Finset Polynomial DSWWeak Score5Actual Score5Shell Score5Branch DSWStrong
namespace Score5Final
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]


theorem coprime (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
   (hne:∃x,ψ x≠1) (κ:ℝ) (hκ:0<κ) : ShellBound DSWSharedReal.pairwise ψ κ := by
  intro η hη hη' δ hδ
  let q:ℝ:=Fintype.card K
  have hq:1<q:=by dsimp [q];exact_mod_cast Fintype.one_lt_card (α:=K)
  have q0 : 0<q:=zero_lt_one.trans hq
  obtain ⟨m,hm⟩:=exists_nat_ge (4/κ)
  have hm':4≤κ*(m:ℝ):=by simpa [mul_comm] using (div_le_iff₀ hκ).mp hm
  obtain ⟨N,hN⟩:=coprime_explicit ψ ha hn hne κ η (δ/2) hκ hη hη' (by positivity) m hm'
  obtain ⟨N',hN'⟩:=coprime_cost hq hκ (by positivity:0<δ/2) m hm'
  obtain ⟨N2,hN2⟩:=values_bdd ψ ha hn hne κ η hκ hη hη'
  refine ⟨max N (max N' N2),?_⟩
  intro n hnn D t hJ j hj hj'
  have h:=hN n (by omega) D hJ j hj hj'
  let M:=Mstar ψ κ η n
  have hM:0≤M:=zero_le_one.trans (one_le_M (hN2 n (by omega)))
  have E0 : (0:ℝ)≤q^(-η*κ*(n:ℝ)):=Real.rpow_nonneg q0.le _
  have half0:(0:ℝ)≤q^((δ/2)*(n:ℝ)):=Real.rpow_nonneg q0.le _
  have hh:(0:ℝ)≤q^(δ*(n:ℝ)):=Real.rpow_nonneg q0.le _
  have hterm:(0:ℝ)≤q^((δ/2)*(n:ℝ))+q^(-η*κ*(n:ℝ))*M:=by positivity
  change _ ≤ q^(δ*(n:ℝ))*(1+Real.sqrt M+q^(-(η*κ/2)*(n:ℝ))*M)
  apply h.trans
  by_cases hs:D.ds.sum=D.a
  · rw [if_pos hs]
    apply (mul_le_mul_of_nonneg_right (hN' n (by omega) D.ds (hs ▸ D.han) D.hd) hterm).trans
    change q^((δ/2)*(n:ℝ))*(q^((δ/2)*(n:ℝ))+q^(-η*κ*(n:ℝ))*M) ≤ _
    have hh2:q^((δ/2)*(n:ℝ))*q^((δ/2)*(n:ℝ))=q^(δ*(n:ℝ)):=by rw [←Real.rpow_add q0];congr 1;ring
    have hc:q^((δ/2)*(n:ℝ))*q^(-η*κ*(n:ℝ)) ≤ q^(δ*(n:ℝ))*q^(-(η*κ/2)*(n:ℝ)):=by
      rw [←Real.rpow_add q0,←Real.rpow_add q0]
      apply Real.rpow_le_rpow_of_exponent_le hq.le
      have :=mul_nonneg (mul_nonneg hη.le hκ.le) (Nat.cast_nonneg (α:=ℝ) n)
      have :=mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) n)
      linarith
    rw [mul_add,hh2,←mul_assoc]
    have hmul:=mul_le_mul_of_nonneg_right hc hM
    nlinarith only [hmul,mul_nonneg hh (Real.sqrt_nonneg M)]
  · rw [if_neg hs]
    positivity
end
end Score5Final
end
