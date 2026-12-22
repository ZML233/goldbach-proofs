import Conjectures.Goldbach.DswStepRoughFourthMoment.StrongAssembly

section
-- StrongShortChildren
open Finset Polynomial Filter
open scoped Classical Topology
noncomputable section
namespace DSWStrong
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private theorem scale_child (ψ:K → ℂ) {κ η δ:ℝ} {n:ℕ} (hη:0<η) (hη':η<1)
    (hB:BddAbove (values ψ κ η n)) (a H r j d:ℕ) (t v c:ℝ)
    (ht:0≤t) (hv:2*(d:ℝ)≤v) (hc:v≤c) (hH:0<H) (hHa:H≤a) (han:a≤n) (hr:0<r)
    (hz:t-v ≤ DSWWeak.tauR a H r j)
    (ds:Multiset ℕ) (hd:∀ l ∈ ds,κ*(n:ℝ)<(l:ℝ)) (f:K[X] → ℂ) (b:K → ℂ)
    (hf:∀ p,‖f p‖≤1) (hb:∀ w,‖b w‖≤1)
    (hout:2*(a+H)≤r → DSWMain.K4 ψ f b a H ds r j≤(Fintype.card K:ℝ)^(δ*n-DSWWeak.tauR a H r j)) :
    (Fintype.card K:ℝ)^((1-η)*t-c)*DSWMain.K4 ψ f b a H ds r j ≤
      (Fintype.card K:ℝ)^(δ*n)+(Fintype.card K:ℝ)^(-2*η*d)*Mstar ψ κ η n := by
  let q:ℝ:=Fintype.card K
  have hq:1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have hp:0<q:=zero_lt_one.trans hq
  let z:=DSWWeak.tauR a H r j
  let F:=DSWMain.K4 ψ f b a H ds r j
  have hF:0≤F:=DSWMain.K4_nonneg ..
  have hm:0≤Mstar ψ κ η n:=zero_le_one.trans (one_le_M hB)
  change q^((1-η)*t-c)*F ≤ q^(δ*n)+q^(-2*η*d)*Mstar ψ κ η n
  by_cases hin:r≤2*(a+H)
  · let D:Datum K κ n:=⟨a,H,r,j,ds,f,b,hH,hHa,han,hr,hin,hd,hf,hb⟩
    have htM:=scaled_le_M hB D
    change q^((1-η)*(tauN a H r j:ℝ))*F≤_ at htM
    rw [tauN_cast a H r j hin] at htM
    have hdiff:(1-η)*t-c ≤ -2*η*d+(1-η)*z := by
      change t-v≤z at hz
      nlinarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hη'.le),
        mul_le_mul_of_nonneg_left hv hη.le]
    calc _ ≤ q^(-2*η*d+(1-η)*z)*F :=
             mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq.le hdiff) hF
         _ = q^(-2*η*d)*(q^((1-η)*z)*F) := by rw [Real.rpow_add hp,mul_assoc]
         _ ≤ q^(-2*η*d)*Mstar ψ κ η n := mul_le_mul_of_nonneg_left htM (Real.rpow_nonneg hp.le _)
         _ ≤ _ := le_add_of_nonneg_left (Real.rpow_nonneg hp.le _)
  · have out:=hout (by omega)
    calc _ ≤ q^((1-η)*t-c)*q^(δ*n-z) := mul_le_mul_of_nonneg_left out (Real.rpow_nonneg hp.le _)
         _ ≤ q^(δ*n) := by
            rw [←Real.rpow_add hp]
            apply Real.rpow_le_rpow_of_exponent_le hq.le
            change t-v ≤ z at hz
            nlinarith [mul_nonneg hη.le ht]
         _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hp.le _) hm)

theorem short_children (ψ : K → ℂ) (hadd : ∀  x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀ x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1) (κ η δ:ℝ) (hκ:0<κ) (hη:0<η) (hη':η<1) (hδ:0<δ) :
    ∃ N:ℕ, ∀ n≥N, ∀ D:Datum K κ n, ∀ j r d e:ℕ,
    let t:=tauN D.a D.H D.r D.j
    let q:ℝ:=Fintype.card K
    j<t → r ∈ win D.a D.H t j → d≤D.a-D.H →
    ∀ ds:Multiset ℕ, (∀ l ∈ ds,κ*(n:ℝ)<(l:ℝ)) →  ∀ (f:K[X] → ℂ)(b:K → ℂ),
    (∀ p,‖f p‖≤1) → (∀ w,‖b w‖≤1) →
    (q^((1-η)*(t:ℝ)-2*d)*DSWMain.K4 ψ f b (D.a-d) D.H ds r (j+e)≤
       q^(δ*n)+q^(-2*η*d)*Mstar ψ κ η n) ∧
    (d<D.H → q^((1-η)*(t:ℝ)-6*d)*DSWMain.K4 ψ f b (D.a-d) (D.H-d) ds r (j+e)≤
       q^(δ*n)+q^(-2*η*d)*Mstar ψ κ η n) := by
  obtain ⟨B,hB⟩:=values_bdd ψ hadd hnorm hne κ η hκ hη hη'
  obtain ⟨U,hU⟩:=DSWWeak.actual_weak_terminal ψ hadd hnorm hne κ δ hκ hδ
  refine ⟨max B U,?_⟩
  intro n hn D j r d e t q hj hr hd ds hds f b hf hb
  have hbdd:=hB n ((le_max_left ..).trans hn)
  have hweak:=hU n ((le_max_right ..).trans hn)
  have ht4:t≤4*D.H := min_le_left _ _
  have ht2:t≤2*(D.a+D.H)-D.r := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨hl,hh⟩:=mem_Icc.mp hr
  have hha:=D.hHa;have hA:=D.han;have hH:=D.hH;have hR:=D.hr'
  have h0:0<r:=by omega
  have hnat1:t+r≤2*(D.a+D.H):=by omega
  have hnat2:D.a+t≤r+D.H+j:=by omega
  have hx : d≤D.a := by omega
  have t4:(t:ℝ)≤4*(D.H:ℝ):=by exact_mod_cast ht4
  have t2:(t:ℝ)+r≤2*((D.a:ℝ)+D.H):=by exact_mod_cast hnat1
  have t3:(D.a:ℝ)+t≤r+D.H+j:=by exact_mod_cast hnat2
  have dn:(0:ℝ)≤d:=Nat.cast_nonneg _
  have en:(0:ℝ)≤e:=Nat.cast_nonneg _
  constructor
  · refine scale_child ψ hη hη' hbdd _ _ _ _ d t (2*d) (2*d) (by positivity) le_rfl le_rfl
      D.hH (by omega) (by omega) h0 ?_ ds hds f b hf hb ?_
    · unfold DSWWeak.tauR
      rw [Nat.cast_sub hx,Nat.cast_add]
      exact le_min (by linarith) (le_min (by linarith) ((show (t:ℝ)-2*d≤r+D.H-((D.a:ℝ)-d)+(j+e) by linarith).trans (le_max_right _ _)))
    · intro h
      exact (hweak _ _ D.hH (by omega) (by omega) ds hds f b hf hb).2.2 _ _ (Or.inr (Or.inl h))
  · intro hdh
    refine scale_child ψ hη hη' hbdd _ _ _ _ d t (4*d) (6*d) (by positivity) (by linarith) (by linarith)
      (by omega) (by omega) (by omega) h0 ?_ ds hds f b hf hb ?_
    · unfold DSWWeak.tauR
      rw [Nat.cast_sub hx,Nat.cast_sub hdh.le,Nat.cast_add]
      exact le_min (by linarith) (le_min (by linarith)
        ((show (t:ℝ)-4*d≤r+((D.H:ℝ)-d)-((D.a:ℝ)-d)+(j+e) by linarith).trans (le_max_right _ _)))
    · intro h
      exact (hweak _ _ (by omega) (by omega) (by omega) ds hds f b hf hb).2.2 _ _ (Or.inr (Or.inl h))
end DSWStrong
end
end
