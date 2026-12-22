import Conjectures.Goldbach.DswStepRoughFourthMoment.PairCofactor4
import Conjectures.Goldbach.DswStepRoughFourthMoment.PairDiagonal4

section
-- PairTotal4
open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Score4DSW
open DSWWeak
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem pair_total (ψ : K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
    (hne:∃x,ψ x≠1) (f:K[X]→ℂ) (β:K→ℂ) (hf:∀x,‖f x‖≤1) (hb:∀x,‖β x‖≤1) (ds:Multiset ℕ)
    (P B B':K[X]) (a H d r j k:ℕ) (hd:d≤a) (hHa:H≤a) (hlong:a-H<d)
    (hP:P∈Mi.M K d) (hB:B∈Mi.M K (a-d)) (hB':B'∈Mi.M K (a-d)) (hk:0<k) :
    let q:ℝ:=Fintype.card K
    let τ:ℕ:=(H+(a-d)+1)^((Fintype.card K)^k)*2^((H+(a-d))/k)
    ∑ p∈Mi.V K H ×ˢ Mi.V K H, ‖wtPair f β H ds (P*B) (P*B') p *
       pairIntegral ψ (P*B) (P*B') p.1 p.2 (X^(a-H)) r j‖ ≤
    q^(2*H)*q^r*(2*τ)*primeConstant (2*ds.card) +
      (if B=B' then q^H*(q^j*q^r*q^r) else 0) := by
  intro q τ
  let U:=Mi.V K H ×ˢ Mi.V K H
  let W:=wtPair f β H ds (P*B) (P*B')
  let F:=fun p:K[X]×K[X]=>‖W p * pairIntegral ψ (P*B) (P*B') p.1 p.2 (X^(a-H)) r j‖
  let g:=fun p:K[X]×K[X]=>p.1*B'=p.2*B
  have diag:=marked_pair_diag ψ hn f β hf hb ds P B B' (X^(a-H)) H r j (Mi.miff.mp hP).1
    (Mi.miff.mp hB).1 (Mi.miff.mp hB').1 ((Mi.miff.mp hB).2.trans (Mi.miff.mp hB').2.symm)
  have hpnon : 0≤primeConstant (2*ds.card):=tsum_nonneg (fun _=>by positivity)
  change (∑p∈U,F p) ≤ _
  rw [←Finset.sum_filter_add_sum_filter_not U g F,add_comm]
  apply add_le_add _ diag
  have he : U.filter (fun p=>¬g p) = U.filter (fun p=>p.1*B'-p.2*B≠0) := by
    ext p;simp [g,sub_eq_zero]
  rw [he]
  by_cases htype : Seat6PrimitiveRow.dt (P*B)=ds ∧ Seat6PrimitiveRow.dt (P*B')=ds
  · have h1 := congrArg Multiset.card htype.1
    have h2 := congrArg Multiset.card htype.2
    simp only [Seat6PrimitiveRow.dt,Multiset.card_map] at h1 h2
    exact marked_pair_off ψ ha hn hne P B B' a H d r j k (2*ds.card) hd hHa hlong hP hB hB' hk (by omega)
      W (fun _ _=>wtPair_le f β H ds hf hb _ _ _)
  · have hz (p:K[X]×K[X]) : W p=0 := by
      by_contra hne
      have h0 := mul_ne_zero_iff.mp hne
      have h1 := (wt_coprime f β H ds (P*B) p.1 h0.1).2
      have h2 : wtA f β H ds (P*B',p.2) ≠ 0 := by
        intro hh;apply h0.2; simp [hh]
      exact htype ⟨h1,(wt_coprime _ _ _ _ _ _ h2).2⟩
    have hF (p:K[X]×K[X]) : F p=0 := by simp [F,hz]
    simp only [hF,sum_const_zero]
    positivity
end Score4DSW
end
end
