import Conjectures.Goldbach.DswStepRoughFourthMoment.LongSharedTerminal6
import Conjectures.Goldbach.DswStepRoughFourthMoment.RecoveryCore
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedActualMixed
import Conjectures.Goldbach.DswStepRoughFourthMoment.SharedSelectorGoal
import Conjectures.Goldbach.DswStepRoughFourthMoment.ShortCertified

section
-- SharedOuter5
open Finset Polynomial DSWWeak DSWStrong
namespace DSWSharedEnd
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 5500000 in
theorem sel_nonneg(m:ℕ):0≤selectorCost m:=by dsimp[selectorCost];positivity
set_option maxHeartbeats 5500000 in
theorem sel_mono {m k:ℕ} (hk:m≤k):selectorCost m≤selectorCost k:=by
  unfold selectorCost
  have hm5 : (5:ℝ)^(4*m) ≤ 5^(4*k):=pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 4 hk)
  have hm24 : 6*(24*(m:ℝ)+1) ≤ 6*(24*(k:ℝ)+1):=by gcongr
  have hmmax : ((max 1 m:ℕ):ℝ) ≤ (max 1 k:ℕ):=by exact_mod_cast max_le_max_left 1 hk
  exact mul_le_mul (mul_le_mul hm24 hm5 (by positivity) (by positivity)) hmmax (by positivity) (by positivity)
set_option maxHeartbeats 5500000 in
theorem selector_growth (q κ δ:ℝ) (hq:1<q) (hκ:0<κ) (hδ:0<δ):
  ∃N:ℕ,∀n≥N,∀ds:Multiset ℕ,ds.sum≤n→(∀d∈ds,κ*(n:ℝ)<(d:ℝ))→
    2*(4*(n:ℝ)+1)*selectorCost ds.card≤q^(δ*(n:ℝ)) := by
  obtain ⟨m,hm⟩:=exists_nat_ge (1/κ)
  have hm1:1≤κ*(m:ℝ):=by simpa [mul_comm] using (div_le_iff₀ hκ).mp hm
  obtain ⟨A,hA⟩:=exists_nat_ge (10*selectorCost m)
  obtain ⟨B,hB⟩:=Seat6Normalize.cost_eventually hq hδ
  refine ⟨max A B+1,?_⟩
  intro n hn ds hsum hd
  have hn0:1≤n:=by omega
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn0
  have hc:=sel_mono (length_bound ds κ n m hn0 hκ hm1 hd hsum)
  have hcc:10*selectorCost m≤n:=le_trans hA (by exact_mod_cast (show A≤n by omega))
  apply le_trans _ (hB n (by omega))
  calc
   _ ≤ 2*(4*(n:ℝ)+1)*selectorCost m :=mul_le_mul_of_nonneg_left hc (by positivity)
   _ ≤ (n:ℝ)^2 :=by nlinarith [mul_le_mul_of_nonneg_left hcc (Nat.cast_nonneg n : 0≤(n:ℝ)),
                                    mul_nonneg (sub_nonneg.mpr hn1) (sel_nonneg m)]
   _ ≤ _ :=pow_le_pow_right₀ hn1 (by decide)
set_option maxHeartbeats 5500000 in
theorem shared_of_selector (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1)
   (hne:∃x,ψ x≠1) (κ:ℝ) (hκ:0<κ) (hs:selector ψ) :
    ShellBound (fun x=>¬DSWSharedReal.pairwise x) ψ κ := by
  intro η hη hη' δ hδ
  let q:ℝ:=Fintype.card K
  have hq1:1<q:=by dsimp[q];exact_mod_cast Fintype.one_lt_card (α:=K)
  have q0:0<q:=zero_lt_one.trans hq1
  obtain ⟨A,hA⟩:=mixed_in_window ψ ha hn hne κ hκ (short_degree ψ ha hn hne κ hκ)
    (Seat6Long.long_degreeBound ψ ha hn hne κ hκ) η (δ/2) hη hη' (by positivity)
  obtain ⟨B,hB⟩:=selector_growth q κ (δ/2) hq1 hκ (by positivity)
  obtain ⟨C,hC⟩:=values_bdd ψ ha hn hne κ η hκ hη hη'
  refine ⟨max A (max B C),?_⟩
  intro n hnN D t hJ j hj hj'
  let I:=win D.a D.H t j
  let sc:=q^((1-η)*(t:ℝ))
  let M:=Mstar ψ κ η n
  let Y:=q^((δ/2)*(n:ℝ))*(Real.sqrt M+q^(-η*κ*(n:ℝ))*M)
  let S:=fun r j=>DSWSharedReal.sample (fun x=>¬DSWSharedReal.pairwise x) ψ D.f D.b D.a D.H D.ds r j
  have hM:0≤M:=zero_le_one.trans (one_le_M (hC n (by omega)))
  have hs0:0<sc:=Real.rpow_pos_of_pos q0 _
  have hY:0≤Y:=by dsimp [Y];positivity
  have hd0:=sel_nonneg D.ds.card
  have hcard:(I.card:ℝ)≤4*(n:ℝ)+1:=by
    have hh:=D.hHa;have hh':=D.han
    dsimp[I,win];rw [Nat.card_Icc];exact_mod_cast (show _ ≤ 4*n+1 by omega)
  change sc*(∑r∈I,(S r j-S r (j+1))) ≤ q^(δ*(n:ℝ))*(1+Real.sqrt M+q^(-(η*κ/2)*(n:ℝ))*M)
  by_cases hd:D.ds.sum=D.a
  · have hh (r) (hr:r∈I) (e:ℕ) (he:e≤1) : sc*|S r (j+e)|≤selectorCost D.ds.card*Y:=by
      have hsample:=hs D.f D.b D.a D.H r (j+e) D.ds hd D.hf (Y/sc) (div_nonneg hY hs0.le)
        (fun d hd' f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂ hf₃ => (le_div_iff₀ hs0).mpr (by
         rw [mul_comm];exact hA n (by omega) D hd hJ j hj hj' r hr e he d hd' f₀ f₁ f₂ f₃ hf₀ hf₁ hf₂ hf₃))
      apply (mul_le_mul_of_nonneg_left hsample hs0.le).trans
      exact le_of_eq (by field_simp)
    calc
     _ = ∑r∈I,sc*(S r j-S r (j+1)):=mul_sum ..
     _ ≤ ∑r∈I,2*selectorCost D.ds.card*Y:=by
       apply sum_le_sum;intro r hr
       have h0:=hh r hr 0 (by decide);have h1:=hh r hr 1 (by decide)
       change sc*|S r j|≤_ at h0
       have h' := mul_le_mul_of_nonneg_left (le_abs_self (S r j)) hs0.le
       have h'' :=mul_le_mul_of_nonneg_left (neg_abs_le (S r (j+1))) hs0.le
       linarith
     _ ≤ (2*(4*(n:ℝ)+1)*selectorCost D.ds.card)*Y:=by
       simp only [sum_const,nsmul_eq_mul]
       calc
        (I.card:ℝ)*(2*selectorCost D.ds.card*Y) ≤ (4*(n:ℝ)+1)*(2*selectorCost D.ds.card*Y) :=
         mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hd0) hY)
        _ = _ := by ring
     _ ≤ q^((δ/2)*(n:ℝ))*Y:=mul_le_mul_of_nonneg_right (hB n (by omega) D.ds (hd ▸ D.han) D.hd) hY
     _ = q^(δ*(n:ℝ))*(Real.sqrt M+q^(-η*κ*(n:ℝ))*M):=by
       dsimp [Y];rw [←mul_assoc,←Real.rpow_add q0];congr 2;ring
     _ ≤ _ :=by
       apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg q0.le _)
       have he0 : -η*κ*(n:ℝ)≤-(η*κ/2)*(n:ℝ):=by
         nlinarith [mul_nonneg (mul_nonneg hη.le hκ.le) (Nat.cast_nonneg n : 0≤(n:ℝ))]
       have hu:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq1.le he0) hM
       linarith
  · have hz (r j):S r j=0:=sample_empty _ ψ ha hn hne D.f D.b D.a D.H r j D.ds hd
    simp_rw [hz];simp only [sub_self,sum_const_zero,mul_zero];positivity
end
end DSWSharedEnd
end
