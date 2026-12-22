import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedHolderFull
import Conjectures.Goldbach.DswStepRoughFourthMoment.StrongAssembly

section
-- SharedActualMixed
open Finset Polynomial DSWWeak DSWStrong
namespace DSWSharedEnd
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem ordinary_in_window (ψ:K→ℂ) {κ η:ℝ} {n:ℕ} (D:Datum K κ n) (hη:η≤1)
    (hBdd:BddAbove (values ψ κ η n)) (j r e:ℕ)
    (hj:j<tauN D.a D.H D.r D.j) (hr:r∈win D.a D.H (tauN D.a D.H D.r D.j) j)
    (F:K[X]→ℂ) (hF:∀p,‖F p‖≤1) :
    (Fintype.card K:ℝ)^((1-η)*(tauN D.a D.H D.r D.j:ℝ))*DSWMain.K4 ψ F D.b D.a D.H D.ds r (j+e) ≤
       Mstar ψ κ η n := by
  let t:=tauN D.a D.H D.r D.j
  change r∈Icc (D.a-D.H+t-j) (2*(D.a+D.H)-t) at hr
  obtain ⟨h₁,h₂⟩:=mem_Icc.mp hr
  have hh:=D.hHa
  have t4 : t≤4*D.H :=min_le_left _ _
  have tN : t≤2*(D.a+D.H)-D.r :=(min_le_right ..).trans (min_le_left ..)
  have tr : t≤tauN D.a D.H r (j+e) := by unfold DSWStrong.tauN;omega
  let D':Datum K κ n :={D with f:=F,r:=r,j:=j+e,hf:=hF,hr:=by change j<t at hj;omega,hr':=by omega}
  have ht':((1-η)*(t:ℝ))≤(1-η)*(tauN D.a D.H r (j+e):ℝ):=
    mul_le_mul_of_nonneg_left (by exact_mod_cast tr) (sub_nonneg.mpr hη)
  have hq:1≤(Fintype.card K:ℝ):=by exact_mod_cast Fintype.card_pos (α:=K)
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq ht') (DSWMain.K4_nonneg ..)).trans
    (scaled_le_M hBdd D')
theorem mixed_in_window (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y)
    (hn:∀x,‖ψ x‖=1) (hne:∃x,ψ x≠1) (κ:ℝ) (hκ:0<κ)
    (short:degreeBound false ψ κ) (long:degreeBound true ψ κ)
    (η δ:ℝ) (hη:0<η) (hη':η<1) (hδ:0<δ) :
    ∃N:ℕ,∀n≥N,∀D:Datum K κ n,
    let t:=tauN D.a D.H D.r D.j
    let q:ℝ:=Fintype.card K
    D.ds.sum=D.a→D.j<t→∀j,D.j≤j→j<t→∀r∈win D.a D.H t j,∀e≤1,∀d∈D.ds,
    ∀ f₀ f₁ f₂ f₃:K[X]→ℂ,(∀p,‖f₀ p‖≤1)→(∀p,‖f₁ p‖≤1)→(∀p,‖f₂ p‖≤1)→(∀p,‖f₃ p‖≤1)→
    q^((1-η)*(t:ℝ))*mixedMark ψ f₀ f₁ f₂ f₃ D.b D.a D.H d r (j+e) D.ds ≤
       q^(δ*(n:ℝ))*(Real.sqrt (Mstar ψ κ η n)+q^(-η*κ*(n:ℝ))*Mstar ψ κ η n) := by
  obtain ⟨N1,h₁⟩:=short η hη hη' δ hδ
  obtain ⟨N2,h₂⟩:=long η hη hη' δ hδ
  obtain ⟨N3,h₃⟩:=values_bdd ψ ha hn hne κ η hκ hη hη'
  refine ⟨max N1 (max N2 N3),?_⟩
  intro n hnn D t q hsum hj j hj0 hj' r hr e he d hd f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂ hf₃
  let sc:=q^((1-η)*(t:ℝ))
  let M:=Mstar ψ κ η n
  let E:=q^(-η*κ*(n:ℝ))
  have hq1 : 1≤q :=by dsimp [q];exact_mod_cast Fintype.card_pos (α:=K)
  have hq:0<q:=zero_lt_one.trans_le hq1
  have hs:0≤sc:=(Real.rpow_pos_of_pos hq _).le
  have hE:0≤E:=(Real.rpow_pos_of_pos hq _).le
  have hbdd:=h₃ n (by omega)
  have hM:0≤M:=zero_le_one.trans (one_le_M hbdd)
  have hE2:E^2=q^(-(2*η*κ)*(n:ℝ)):=by dsimp[E];rw [sq,←Real.rpow_add hq];congr 1;ring
  have hv (F:K[X]→ℂ) (hF:∀p,‖F p‖≤1):
      sc*degreeMoment ψ F D.b D.a D.H d r (j+e) D.ds ≤ q^(δ*(n:ℝ))*(1+E^2*M) :=by
    rw [hE2]
    by_cases h:d≤D.a-D.H
    · exact h₁ n (by omega) D hsum hj j hj0 hj' r hr e he d hd h F hF
    · exact h₂ n (by omega) D hsum hj j hj0 hj' r hr e he d hd (lt_of_not_ge h) F hF
  exact aggregate ψ f₀ f₁ f₂ f₃ D.b D.a D.H d r (j+e) D.ds sc (q^(δ*n)) M E hs
    (Real.one_le_rpow hq1 (mul_nonneg hδ.le (Nat.cast_nonneg _))) hM hE
    (hv _ hf₀) (hv _ hf₁) (ordinary_in_window ψ D hη'.le hbdd j r e hj' hr _ hf₂)
    (ordinary_in_window ψ D hη'.le hbdd j r e hj' hr _ hf₃)
end
end DSWSharedEnd
end
