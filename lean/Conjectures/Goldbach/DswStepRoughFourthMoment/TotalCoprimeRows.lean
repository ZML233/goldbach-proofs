import Conjectures.Goldbach.DswStepRoughFourthMoment.ChildBudget3
import Conjectures.Goldbach.DswStepRoughFourthMoment.ShellChildren

section
-- TotalCoprimeRows
open Finset Polynomial DSWWeak Score5Actual Score5Shell Score5Branch DSWStrong
namespace Score5Final
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]


theorem coprime_explicit (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
   (hne:∃x,ψ x≠1) (κ η δ:ℝ) (hκ:0<κ) (hη:0<η) (hη':η<1) (hδ:0<δ)
   (m:ℕ) (hm:4≤κ*(m:ℝ)) :
   ∃ N:ℕ,∀n≥N,∀D:Datum K κ n,
    let t:=tauN D.a D.H D.r D.j
    let q:ℝ:=Fintype.card K
    D.j<t→∀j,D.j≤j→j<t→
     q^((1-η)*(t:ℝ))*DSWSharedReal.shell DSWSharedReal.pairwise ψ D.f D.b D.a D.H D.ds (win D.a D.H t j) j ≤
      if D.ds.sum=D.a then (2*(4*(n:ℝ)+1)^3*((5*(2*(m+1):ℕ):ℝ)^(4*D.ds.card)))*
       (q^(δ*(n:ℝ))+q^(-η*κ*(n:ℝ))*Mstar ψ κ η n) else 0 := by
  obtain ⟨N1,hN⟩:=child_budget ψ ha hn hne hκ hη hη' hδ
  obtain ⟨N2,hN'⟩:=values_bdd ψ ha hn hne κ η hκ hη hη'
  refine ⟨max N1 N2+1,?_⟩
  intro n hnN D t q hJ j hj hj'
  let L:=D.a-D.H+t-j
  let B:=2*(D.a+D.H)-t
  let sc:=q^((1-η)*(t:ℝ))
  let Y:=q^(δ*(n:ℝ))+q^(-η*κ*(n:ℝ))*Mstar ψ κ η n
  let C:=((5*(2*(m+1):ℕ):ℝ)^(4*D.ds.card))
  have C0:0≤C:=by dsimp [C];positivity
  have q0:0<q:=Nat.cast_pos.mpr Fintype.card_pos
  have sc0:0<sc:=Real.rpow_pos_of_pos q0 _
  have hr := D.hr'
  have hHa := D.hHa
  have han := D.han
  have hM:=one_le_M (hN' n (by omega))
  have hy:0≤Y:=by dsimp [Y];exact add_nonneg (Real.rpow_nonneg q0.le _) (mul_nonneg (Real.rpow_nonneg q0.le _) (zero_le_one.trans hM))
  have ht4 : t≤4*D.H := min_le_left _ _
  have htr : t≤2*(D.a+D.H)-D.r := (min_le_right ..).trans (min_le_left ..)
  have htj : t≤D.r+D.H+D.j-D.a := (min_le_right ..).trans (min_le_right ..)
  have hL:1≤L:=by dsimp[L];omega
  have hLB:L≤B:=by dsimp[L,B];omega
  have hrel:B+L+j=3*D.a+D.H:=by dsimp[L,B];omega
  have hB:B≤4*n:=by dsimp[B];omega
  change sc*DSWSharedReal.shell _ ψ D.f D.b D.a D.H D.ds (Icc L B) j≤_
  split_ifs with hs
  · calc
     _ ≤ 2*(4*(n:ℝ)+1)^3*(C*Y) := by
       apply finite_bound ψ ha hn hne D.f D.b D.a D.H j L B n D.ds D.hH D.hHa hL hLB hrel D.han sc (C*Y) sc0.le (mul_nonneg C0 hy)
       intro i hi l hl h hh e he
       by_cases hi0:(i:ℝ)≤κ*n
       · rw [small_i ψ D.f D.b D.a D.H (l-h) (j+e) i h n D.ds κ D.hd (mem_Icc.mp hi).1 hi0]
         simpa using mul_nonneg C0 hy
       · let P:ℝ:=q^(i+h)
         have p0:0<P:=pow_pos q0 _
         have Hk (F:K[X]→ℂ) (hF:∀p,‖F p‖≤1) :
             DSWMain.K4 ψ F D.b D.a D.H D.ds (l-h) (j+e) ≤ Y*P/sc := by
           apply (le_div_iff₀ sc0).mpr
           have Hk':sc*(DSWMain.K4 ψ F D.b D.a D.H D.ds (l-h) (j+e)/P)≤Y :=
             hN n (by omega) D j i h l e hj hj' (le_of_not_ge hi0) hl (by simpa using mem_range.mp hh) F hF
           rw [←mul_div_assoc] at Hk'
           simpa [mul_comm] using (div_le_iff₀ p0).mp Hk'
         have hz:=child_bound ψ ha hn hne D.f D.b D.a D.H B (l-h) (j+e) i h n m D.ds κ (by omega) hB hκ hm (mem_Icc.mp hi).2 D.hd D.hf _ Hk
         apply (mul_le_mul_of_nonneg_left hz sc0.le).trans
         change sc*(C*(Y*P/sc)/P) ≤ C*Y
         exact le_of_eq (by field_simp <;> ring)
     _ = _ := by dsimp [C,Y];ring
  · have hz:=finite_bound ψ ha hn hne D.f D.b D.a D.H j L B n D.ds D.hH D.hHa hL hLB hrel D.han sc 0 sc0.le le_rfl (by
      intro i hi l hl h hh e he
      rw [bad_type ψ D.f D.b D.a D.H (l-h) (j+e) i h D.ds hs];simp)
    simpa using hz
end
end Score5Final
end
