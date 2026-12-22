import Conjectures.Goldbach.DswStepRoughFourthMoment.LongShellBudget6

section
-- LongSharedTerminal6
open Finset Polynomial Filter DSWStrong DSWWeak DSWSharedEnd
open scoped Classical Topology
noncomputable section
namespace Seat6Long
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
theorem long_degreeBound (ψ:K→ℂ) (ha:∀x y,ψ (x+y)=ψ x*ψ y) (hn:∀x,‖ψ x‖=1) (hnt:∃x,ψ x≠1)
    (κ:ℝ) (hκ:0<κ) : degreeBound true ψ κ := by
  intro η hη hη' δ hδ
  obtain ⟨M,k,hκM,hk,hg⟩:=uniform_gates (K:=K) κ δ hκ hδ
  obtain ⟨N,hN⟩:=eventually_atTop.mp hg
  obtain ⟨N',hN'⟩:=values_bdd ψ ha hn hnt κ η hκ hη hη'
  refine ⟨max N N',?_⟩
  intro n hnorm D t q heq _ j _ hj r hr e he d hd hlong F hF
  obtain ⟨hn0,h2,hqS,hnS,hMS,hpcS,hS16,htau⟩:=hN n ((le_max_left ..).trans hnorm)
  have hq:1<q:=by dsimp[q];exact_mod_cast Fintype.one_lt_card (α:=K)
  have hq0:0<q:=by linarith
  let s:=q^(δ/16*(n:ℝ))
  have hs0:0≤s:=by dsimp [s];positivity
  have h1:1≤s:=by linarith [show 2≤s from h2]
  have ht4:t≤4*D.H := min_le_left ..
  have hta:t≤2*(D.a+D.H) := ((min_le_right ..).trans (min_le_left ..) : t≤2*(D.a+D.H)-D.r).trans (Nat.sub_le ..)
  have hwin:=mem_Icc.mp hr
  change D.a-D.H+t-j≤r ∧ r≤2*(D.a+D.H)-t at hwin
  have hHa:=D.hHa
  have hH:=D.hH
  have han:=D.han
  have hr':0<r:=by omega
  have hld:D.a-D.H<d:=hlong
  have hda:d≤D.a:=by obtain ⟨m,hm⟩:=Multiset.exists_cons_of_mem hd;rw [hm,Multiset.sum_cons] at heq;omega
  have huc (u:K[X]) (hu:u∈Mi.V K (j+e)) : cap u D.a D.H r k≤2*s := by
    have hud:u.natDegree≤j+e := by
      by_cases hz:u=0
      · simp [hz]
      · exact ((natDegree_lt_iff_degree_lt hz).mpr (Mi.memV.mp hu)).le
    have hdeg:=natDegree_mul_le (p:=(X:K[X])^(D.a-D.H)) (q:=u)
    rw [natDegree_X_pow] at hdeg
    unfold cap
    have hc:=htau (r+max (D.a+1) ((X:K[X])^(D.a-D.H)*u).natDegree) (by omega)
    linarith [show env (Fintype.card K) k (r+max (D.a+1) ((X:K[X])^(D.a-D.H)*u).natDegree)≤s from hc]
  let Z:=degreeMoment ψ F D.b D.a D.H d r (j+e) D.ds
  let T:=env (Fintype.card K) k (D.H+(D.a-d))
  let U:=2*(D.ds.card:ℝ)*q^3*(D.H:ℝ)^2*(2*s)^2
  let C:=2*T*primeConstant (2*D.ds.card)
  have hT:0≤T:=by dsimp[T,env];positivity
  have hU:0≤U:=by dsimp[U];positivity
  have hpc:0≤primeConstant (2*D.ds.card):=tsum_nonneg fun _=>by positivity
  have hC:0≤C:=by dsimp [C];positivity
  have hz:=moment_explicit ψ ha hn hnt F hF D.b D.hb D.ds D.a D.H r (j+e) d k hr' hH hHa hk hda hld (2*s) huc
  change Z ≤ U/q^(D.a+D.H)*(C/q^(d+(j+e))+q^r/q^(D.a+D.H)) at hz
  have hzt:=scale_shell q Z U C (D.a+D.H) (d+(j+e)) r t hq.le hU hC (by omega) (by omega) hz
  have hmnat:=length_bound D.ds κ n M hn0 hκ hκM D.hd (heq.trans_le han)
  have hmsc:(D.ds.card:ℝ)≤s := (show (D.ds.card:ℝ)≤M by exact_mod_cast hmnat).trans hMS
  have hps:primeConstant (2*D.ds.card) ≤ s:=(constant_mono (Nat.mul_le_mul_left _ hmnat)).trans hpcS
  have hTs:T≤s:=htau (D.H+(D.a-d)) (by omega)
  have hsmall:=polynomial_loss s q (D.H:ℝ) D.ds.card (primeConstant (2*D.ds.card)) T h2 hq0.le hqS
    (Nat.cast_nonneg _) ((show (D.H:ℝ)≤n from by exact_mod_cast hHa.trans han).trans hnS)
    (Nat.cast_nonneg _) hmsc hpc hps hT hTs
  have hZ:0≤Z:=by dsimp[Z,degreeMoment]; exact div_nonneg (sum_nonneg (fun _ _=>sq_nonneg _)) (by positivity)
  have hMstar:1≤Mstar ψ κ η n:=one_le_M (hN' n ((le_max_right ..).trans hnorm))
  calc q^((1-η)*(t:ℝ))*Z ≤ q^t*Z := by
         apply mul_le_mul_of_nonneg_right _ hZ
         rw [←Real.rpow_natCast q t];apply Real.rpow_le_rpow_of_exponent_le hq.le
         exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
       _ ≤ U*(C+1) := hzt
       _ ≤ s^16 := hsmall
       _ = q^(δ*(n:ℝ)) := hS16
       _ ≤ _ := by
         apply le_mul_of_one_le_right (by positivity)
         exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hq0.le _) (zero_le_one.trans hMstar))
end Seat6Long
end
end
