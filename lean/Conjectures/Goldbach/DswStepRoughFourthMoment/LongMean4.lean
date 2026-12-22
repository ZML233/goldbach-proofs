import Conjectures.Goldbach.DswStepRoughFourthMoment.MarkedIntegral4
import Conjectures.Goldbach.DswStepRoughFourthMoment.PairTotal4

section
-- LongMean4
open Polynomial Finset
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem fixed_mark_bound (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hne:∃x,ψ x≠1) (f:K[X]→ℂ) (β:K→ℂ) (hf:∀x,‖f x‖≤1) (hb:∀x,‖β x‖≤1) (ds:Multiset ℕ)
    (P:K[X]) (a H d r j k:ℕ) (hd:d≤a) (hHa:H≤a) (hlong:a-H<d) (hP:P∈Mi.M K d) (hk:0<k) :
    let q:ℝ:=Fintype.card K
    let τ:ℕ:=(H+(a-d)+1)^((Fintype.card K)^k)*2^((H+(a-d))/k)
    markedIntegral ψ f β a H d r j ds P ≤
      q^(a-d)*(q^(a-d)*(q^(2*H)*q^r*(2*τ)*primeConstant (2*ds.card)) + q^H*(q^j*q^r*q^r)) := by
  intro q τ
  let E:=markedIntegral ψ f β a H d r j ds P
  let L:=q^(2*H)*q^r*(2*(τ:ℝ))*primeConstant (2*ds.card)
  let I:=q^H*(q^j*q^r*q^r)
  let M:=Mi.M K (a-d)
  let V:=Mi.V K H ×ˢ Mi.V K H
  let F:=fun (B C:K[X]) (p:K[X]×K[X])=>wtPair f β H ds (P*B) (P*C) p *
    pairIntegral ψ (P*B) (P*C) p.1 p.2 (X^(a-H)) r j
  have hh : (E:ℂ)=∑ B∈M,∑ C∈M,∑ p∈V,F B C p := marked_integral_expand ψ f β a H d r j ds P
  have nonneg:E≥0 := by exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>sq_nonneg _)))
  have e : ‖(E:ℂ)‖=E := by simp [Complex.norm_real, abs_of_nonneg nonneg,Real.norm_of_nonneg nonneg]
  calc
    E = ‖∑ B∈M,∑ C∈M,∑ p∈V,F B C p‖ := by rw [←hh,e]
    _ ≤ ∑ B∈M,∑ C∈M,∑ p∈V, ‖F B C p‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro B _;exact (norm_sum_le _ _).trans (sum_le_sum (fun C _=>norm_sum_le _ _))
    _ ≤ ∑ B∈M,∑ C∈M, (L+if B=C then I else 0) :=
       sum_le_sum (fun B hB=>sum_le_sum (fun C hC=>pair_total ψ ha hn hne f β hf hb ds P B C a H d r j k hd hHa hlong hP hB hC hk))
    _ = q^(a-d)*(q^(a-d)*L+I) := by
      have ee (B:K[X]) (hB:B∈M) : (∑ C∈M,(L+if B=C then I else 0))=q^(a-d)*L+I := by
        rw [sum_add_distrib];simp [M,Mi.cardM,q,hB]
      rw [sum_congr rfl ee]
      simp [M,q,Mi.cardM];ring




theorem long_mean (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hne:∃x,ψ x≠1) (f:K[X]→ℂ) (β:K→ℂ) (hf:∀x,‖f x‖≤1) (hb:∀x,‖β x‖≤1) (ds:Multiset ℕ)
    (Ps: Finset K[X]) (a H d r j k:ℕ) (hd:d≤a) (hHa:H≤a) (hlong:a-H<d) (hp:Ps⊆Mi.M K d) (hk:0<k) :
    let q:ℝ:=Fintype.card K
    let τ:ℕ:=(H+(a-d)+1)^((Fintype.card K)^k)*2^((H+(a-d))/k)
    (∑ P∈Ps, markedIntegral ψ f β a H d r j ds P)/q^(2*(a+H)+r+j) ≤
      (2*τ)*primeConstant (2*ds.card)/q^(d+j) + q^r/q^(a+H) := by
  intro q τ
  have hq:q>0 := by dsimp [q];exact_mod_cast Fintype.card_pos (α:=K)
  let C:ℝ:=(2*τ)*primeConstant (2*ds.card)
  let F:=q^(a-d)*(q^(a-d)*(q^(2*H)*q^r*C)+q^H*(q^j*q^r*q^r))
  have hc:0≤C:=mul_nonneg (by positivity) (tsum_nonneg (fun _=>by positivity))
  have hF:0≤F:=by dsimp only [F]; positivity
  have e : (∑ P∈Ps,markedIntegral ψ f β a H d r j ds P)≤q^d*F := by
    calc _ ≤ ∑ _P∈Ps,F := by
            apply sum_le_sum;intro P hP
            simpa only [F,C,mul_assoc] using fixed_mark_bound ψ ha hn hne f β hf hb ds P a H d r j k hd hHa hlong (hp hP) hk
         _ ≤ ∑ _P∈Mi.M K d,F := sum_le_sum_of_subset_of_nonneg hp (by intros;exact hF)
         _ = _ := by simp [Mi.cardM,q]
  apply (div_le_iff₀ (pow_pos hq _)).mpr
  apply e.trans
  change q^d*F ≤ (C/q^(d+j)+q^r/q^(a+H))*q^(2*(a+H)+r+j)
  have a1 : (q^(d+j))*q^(d+2*(a-d)+2*H+r) = q^(2*(a+H)+r+j) := by
    rw [←pow_add];congr 1;omega
  have a2 : q^(a+H)*q^(d+(a-d)+H+j+r)=q^(2*(a+H)+r+j) := by
    rw [←pow_add];congr 1;omega
  have main : C/q^(d+j)*q^(2*(a+H)+r+j)=C*q^(d+2*(a-d)+2*H+r) := by rw [←a1];field_simp
  have diag : q^r/q^(a+H)*q^(2*(a+H)+r+j)=q^r*q^(d+(a-d)+H+j+r) := by rw [←a2];field_simp
  dsimp only [F]
  rw [add_mul,main,diag]
  simp only [pow_add,pow_mul]
  exact le_of_eq (by ring)
end Score4DSW
end
end
