import Conjectures.Goldbach.DswStepRoughFourthMoment.DescendantSaving
import Conjectures.Goldbach.DswStepRoughFourthMoment.StrongAssembly

section
-- ChildBudget3
open Finset Polynomial DSWWeak
open scoped Classical
noncomputable section
namespace DSWStrong
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]

theorem child_budget (ψ:K→ℂ) (hadd:∀x y,ψ (x+y)=ψ x*ψ y)
    (hnorm:∀x,‖ψ x‖=1) (hne:∃x,ψ x≠1) {κ η δ:ℝ}
    (hκ:0<κ) (hη:0<η) (hη':η<1) (hδ:0<δ) :
    ∃ N:ℕ, ∀ n≥N, ∀ D:Datum K κ n, ∀ j i h l e:ℕ,
    let t:=tauN D.a D.H D.r D.j
    let L:=D.a-D.H+t-j
    D.j≤j → j<t → κ*(n:ℝ)≤(i:ℝ) → l∈Ico (L-i) (L+i) → h≤l →
    ∀ F:K[X]→ℂ, (∀p,‖F p‖≤1) →
    let q:ℝ:=Fintype.card K
    q^((1-η)*(t:ℝ))*(DSWMain.K4 ψ F D.b D.a D.H D.ds (l-h) (j+e)/q^(i+h)) ≤
      q^(δ*(n:ℝ)) + q^(-η*κ*(n:ℝ))*Mstar ψ κ η n := by
  classical
  obtain ⟨N₁,h₁⟩:=values_bdd ψ hadd hnorm hne κ η hκ hη hη'
  obtain ⟨N₂,h₂⟩:=actual_weak_terminal ψ hadd hnorm hne κ δ hκ hδ
  refine ⟨max N₁ N₂,?_⟩
  intro n hn D j i h l e t L hj hlt hi hl hh F hF q
  have hb:=h₁ n ((le_max_left ..).trans hn)
  have hM:0≤Mstar ψ κ η n:= (one_le_M hb).trans' zero_le_one
  have hq:1<q:=by dsimp [q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hqp:=zero_lt_one.trans hq
  have hr:=D.hr'
  have hHa:=D.hHa
  have h4:t≤4*D.H := min_le_left _ _
  have hupper:t≤2*(D.a+D.H)-D.r := (min_le_right _ _).trans (min_le_left _ _)
  have hlow:t≤D.r+D.H+D.j-D.a := (min_le_right _ _).trans (min_le_right _ _)
  have hl' := mem_Ico.mp hl
  have hLB:L+t≤2*(D.a+D.H) := by dsimp [L];omega
  have hto : t ≤ (l-h)+D.H+(j+e)-D.a + (i+h) := by dsimp [L] at hl';omega
  have hmid : t+(l-h)≤2*(D.a+D.H)+(i+h) := by omega
  have hpos : 0≤q^(-η*κ*(n:ℝ))*Mstar ψ κ η n := mul_nonneg (Real.rpow_nonneg hqp.le _) hM
  by_cases cond : 0<l-h ∧ l-h≤2*(D.a+D.H)
  · let C:Datum K κ n:={D with r:=l-h,j:=j+e,f:=F,hr:=cond.1,hr':=cond.2,hf:=hF}
    have hchild:t≤tauN D.a D.H (l-h) (j+e)+(i+h) := by
      unfold tauN;omega
    have hh' : (t:ℝ)-(i:ℝ)-h ≤ (tauN D.a D.H (l-h) (j+e):ℝ) := by
      have h0:(t:ℝ)≤(tauN D.a D.H (l-h) (j+e):ℝ)+((i:ℝ)+h):=by exact_mod_cast hchild
      linarith
    exact (Score5Descend.shrink i h hq hη.le hη'.le hi hh' (DSWMain.K4_nonneg ..) hM (scaled_le_M hb C)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hqp.le _))
  · let t':ℝ:=(t:ℝ)-i-h
    have htj:t≤j+e+(i+h) := by
      dsimp [L] at hl';omega
    have hj':t'≤(j+e:ℕ) := by
      have h0:(t:ℝ)≤((j:ℝ)+e)+(i+h):=by exact_mod_cast htj
      dsimp [t'];push_cast;linarith
    have hh4:t'≤4*(D.H:ℝ) := by
      have h0:(t:ℝ)≤4*(D.H:ℝ):=by exact_mod_cast h4
      dsimp [t'];linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) h]
    have hhR:t'≤2*((D.a:ℝ)+D.H)-(l-h:ℕ) := by
      have h0:(t:ℝ)+(l-h:ℕ)≤2*((D.a:ℝ)+D.H)+(i+h):=by exact_mod_cast hmid
      dsimp [t'];linarith
    have ht := (h₂ n ((le_max_right ..).trans hn) D.a D.H D.hH D.hHa D.han D.ds D.hd
      F D.b hF D.hb).1 (l-h) (j+e) t' hj' hh4 hhR
    have hd:0<q^(i+h):=pow_pos hqp _
    apply le_trans _ (le_add_of_nonneg_right hpos)
    calc
      _ ≤ q^((1-η)*(t:ℝ))*(q^(δ*(n:ℝ)-t')/q^(i+h)) := by gcongr
      _ = q^((1-η)*(t:ℝ)+(δ*(n:ℝ)-t')-((i:ℝ)+h)) := by
        rw [← Nat.cast_add,← Real.rpow_natCast q (i+h),← Real.rpow_sub hqp,← Real.rpow_add hqp]
        congr 1;ring
      _ ≤ q^(δ*(n:ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hq.le
        dsimp[t'];nlinarith [mul_nonneg hη.le (Nat.cast_nonneg (α:=ℝ) t)]
end DSWStrong
end
end
