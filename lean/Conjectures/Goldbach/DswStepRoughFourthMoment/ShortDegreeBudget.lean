import Conjectures.Goldbach.DswStepRoughFourthMoment.ShortDegreeAggregate

section
-- ShortDegreeBudget
open Finset Polynomial Filter DSWStrong
open scoped Classical Topology
noncomputable section
namespace DSWSharedEnd
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem short_degree_from_mark_reindex (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀x, ‖ψ x‖=1) (hne : ∃x, ψ x≠1) (κ:ℝ) (hκ:0<κ)
    (mark : ∀(F:K[X]→ℂ) (b:K→ℂ) (a H d r j:ℕ) (ds:Multiset ℕ) (P:K[X]),
      P∈primes K d → 0<d → 0<H → H+d≤a → (∀p,‖F p‖≤1) →
      let q:ℝ:=Fintype.card K
      let f := Seat6SliceWeights.mask P F
      let ds' := ds - Seat6PrimitiveRow.dt P
      oneMark ψ F b a H d r j ds P ≤
        8*(DSWMain.K4 ψ f b (a-d) H ds' r j/q^(4*d) +
          (if d<H then DSWMain.K4 ψ f b (a-d) (H-d) ds' r j/q^(8*d) else 0))) :
    degreeBound false ψ κ := by
  intro η hη hη' δ hδ
  let q:ℝ:=Fintype.card K
  have hq:1<q:=by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have qp:0<q:=zero_lt_one.trans hq
  have e:0<δ/2:=by positivity
  obtain ⟨N,hN⟩:=short_children ψ hadd hnorm hne κ η (δ/2) hκ hη hη' e
  obtain ⟨B,hB⟩:=values_bdd ψ hadd hnorm hne κ η hκ hη hη'
  obtain ⟨T,hT⟩:=eventually_atTop.mp (DSWWeak.linear_cost q (δ/2) hq e)
  refine ⟨max (max N B) (max T 2),?_⟩
  intro n hn D t q0 hsum hjD j hj0 hj r hr k hk d hd hs F hf
  have nn:N≤n:=(le_max_left ..).trans ((le_max_left ..).trans hn)
  have nb:B≤n:=(le_max_right ..).trans ((le_max_left ..).trans hn)
  have nt:T≤n:=(le_max_left ..).trans ((le_max_right ..).trans hn)
  have n2:2≤n:=(le_max_right ..).trans ((le_max_right ..).trans hn)
  have hs':d≤D.a-D.H:=by simpa using hs
  let m:=Mstar ψ κ η n
  let U:=q^((δ/2)*n)+q^(-2*η*d)*m
  let Z:=q^(-(2*η*κ)*(n:ℝ))*m
  have hm:0≤m:=zero_le_one.trans (one_le_M (hB n nb))
  have hZ:0≤Z:=mul_nonneg (Real.rpow_nonneg qp.le _) hm
  have hU:0≤U:=add_nonneg (Real.rpow_nonneg qp.le _) (mul_nonneg (Real.rpow_nonneg qp.le _) hm)
  have rough:=D.hd d hd
  have small:(0:ℝ)<d:=lt_trans (mul_pos hκ (by exact_mod_cast (show 0<n by omega))) rough
  have hdp:0<d:=by exact_mod_cast small
  have hshort:D.H+d≤D.a:=by have h:=D.hHa;omega
  let s:=(1-η)*(t:ℝ)
  have z : q^s*degreeMoment ψ F D.b D.a D.H d r (j+k) D.ds ≤ 16*U := by
    apply degree_from_per_prime _ _ _ _ _ _ _ _ _ s (16*U) (mul_nonneg (by norm_num) hU)
    intro P hP
    let f' := Seat6SliceWeights.mask P F
    let ds' := D.ds - Seat6PrimitiveRow.dt P
    have hds:∀l∈ds',κ*(n:ℝ)<(l:ℝ):=fun l hl=>D.hd l (Multiset.mem_of_le (Multiset.sub_le_self _ _) hl)
    have bnds:= hN n nn D j r d k hj hr hs' ds' hds f' D.b (Seat6SliceWeights.maskedBound P F hf) D.hb
    have first:=mark F D.b D.a D.H d r (j+k) D.ds P hP hdp D.hH hshort hf
    exact (mul_le_mul_of_nonneg_left first (Real.rpow_nonneg qp.le _)).trans
      (child_budget_combine q s U _ _ d D.H qp hU bnds.1 bnds.2)
  have e1 : q^(-2*η*d)*m ≤ Z := by
    apply mul_le_mul_of_nonneg_right _ hm
    apply Real.rpow_le_rpow_of_exponent_le hq.le
    nlinarith [mul_lt_mul_of_pos_left rough hη]
  have hE:1≤q^((δ/2)*(n:ℝ)):=Real.one_le_rpow hq.le (by positivity)
  have u1:U ≤ q^((δ/2)*(n:ℝ))*(1+Z) := by
    dsimp[U]
    nlinarith [mul_le_mul_of_nonneg_right hE hZ]
  have h16:(16:ℝ)≤q^((δ/2)*(n:ℝ)):=by
    have h:=hT n nt
    have nn2:(2:ℝ)≤n:=by exact_mod_cast n2
    push_cast at h;linarith
  calc _ ≤ 16*U := z
       _ ≤ q^((δ/2)*(n:ℝ))*(q^((δ/2)*(n:ℝ))*(1+Z)) := mul_le_mul h16 u1 hU (Real.rpow_nonneg qp.le _)
       _ = _ := by rw [←mul_assoc,←Real.rpow_add qp,show δ/2*(n:ℝ)+δ/2*n=δ*n by ring]
end DSWSharedEnd
end
end
