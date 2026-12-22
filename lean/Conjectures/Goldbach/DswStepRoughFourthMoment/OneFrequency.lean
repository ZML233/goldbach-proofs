import Conjectures.Goldbach.DswStepRoughFourthMoment.CoprimeMark

section
-- OneFrequency
open Finset Polynomial DSWWeak Score5Actual Score5Shell Score5Mark
namespace Score5Actual
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem active_degrees (f:K[X]→ℂ) (b:K→ℂ) (H:ℕ) (ds:Multiset ℕ) (x:Rows K)
    (hw:wt f b H ds x≠0) (i:Fin 4) (p:K[X]) (hp:p∈Score5Weighted.supp (x i).1) :
    p.natDegree∈ds := by
  by_contra hn
  have h0 : rowweight f b H ds (x i)=0 := by
    unfold rowweight
    apply if_neg;intro h
    apply hn;rw [←h.2.2];exact Multiset.mem_map.mpr ⟨p,Multiset.mem_toFinset.mp hp,rfl⟩
  apply hw
  unfold wt wt4
  apply prod_eq_zero (mem_univ i)
  simp [pick4,h0]
theorem single_frequency (ψ:K→ℂ) (ha:∀s t,ψ (s+t)=ψ s*ψ t) (hn:∀s,‖ψ s‖=1)
    (hne:∃s,ψ s≠1) (f:K[X]→ℂ) (b:K→ℂ) (a H B r j:ℕ) (ds:Multiset ℕ)
    (z z':ℂ) (C M:ℝ) (hC:0<C) (hf:∀p,‖f p‖≤1)
    (hg:∀p:K[X],p.natDegree∈ds→‖Score5Weights.g B z z' p‖≤C)
    (hK:∀F:K[X]→ℂ,(∀p,‖F p‖≤1)→DSWMain.K4 ψ F b a H ds r j≤M) :
    ‖∑x∈rows K a H,wt f b H ds x*infinityIndicator x a H j*
       Score5DSW.summed ψ (prodD x) (num4 x) r*marks (Score5Weights.g B z z') x‖ /
       (Fintype.card K:ℝ)^(4*(a+H)) ≤ (5*C)^(4*ds.card)*M := by
  let g:=Score5Weights.g (K:=K) B z z'
  let g0 (p:K[X]):ℂ:=if p.natDegree∈ds then g p else 0
  have hg0 (p:K[X]):‖g0 p‖≤C := by dsimp [g0];split_ifs with hp;exact hg p hp;simpa using hC.le
  have h:=filtered_bound hC ψ ha hn hne f g0 b a H ds r j hf hg0 M hK
  let q:ℝ:=Fintype.card K
  have hterm (x:Rows K):
      wt f b H ds x*infinityIndicator x a H j*Score5DSW.summed ψ (prodD x) (num4 x) r*marks g x =
      (Z ψ f b a H ds r j x*marks g0 x)/(Fintype.card K:ℂ)^r := by
    by_cases hw:wt f b H ds x=0
    · simp only [wt] at hw
      simp [wt,hw,Z]
    · have he : marks g0 x=marks g x := by
        apply prod_congr rfl;intro i _
        apply prod_congr rfl;intro p hp
        exact if_pos (active_degrees f b H ds x hw i p hp)
      rw [he]
      simp only [Z,wt,infinityIndicator,Score5DSW.summed,cfreq]
      split_ifs <;> ring
  change ‖∑x∈rows K a H,wt f b H ds x*infinityIndicator x a H j*
       Score5DSW.summed ψ (prodD x) (num4 x) r*marks g x‖ / _ ≤ _
  simp_rw [hterm]
  rw [←sum_div,norm_div,norm_pow,Complex.norm_natCast,div_div,mul_comm ((Fintype.card K:ℝ)^r),←pow_add]
  exact h
end
end Score5Actual
end
