import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Trim
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Joint

/- SPDX-License-Identifier: Apache-2.0
The final limiting argument adapts BuchstabD1aMultibandL2c/WeightTransfer.lean,
Goldbach-Proofs contributors. The prime mark sum is first restricted
to marks coprime to the individual input n. We enlarge that sum only
after applying the upper sieve estimate for each n.
-/
noncomputable section
namespace L4Edge
open Finset Filter WangSieve Dyadic2k.RI L2cCurve
open Goldbach.Dyadic2k.HighModulus
open L2c07.Ordered (phiW)
open scoped Classical

variable {N k : ℕ} {a b g η m κ V : ℝ} {A B : Weight}

private theorem compare_main (hL : Level N m) (hNk : N ≤ 2^k)
    (ha : 0.3328 ≤ a) (hg : g = 0.5709-b) (hv : ValidR g true)
    (hη : η ≤ cutR g) (hk : 0 < κ) (hs : SeedPair η κ N A B)
    (hr : Along true (densityLimit (cutR g) * rawR N η (g+0.000002) g true)
      (changed true (feeR g true) κ * rosserDensityProduct (WangSieve.band η (cutR g) N)))
    (hb : (∑ n ∈ range N, W N m n) ≤ V * N / Real.log N) :
    Real.log N * (∑ n ∈ oddRange N, W N m n *
      oddTotientMass (WangS7.hbMax k) (subline N η g (marked N a b) B n)) ≤
      V * marginal a b N * densityRatio (cutR g) N * basic true (feeR g true) κ /
        densityLimit (cutR g) * base N := by
  have hN := hL.size
  have hp : (0:ℝ) < N := by positivity
  have hl := Real.log_pos (by exact_mod_cast hN : (1:ℝ) < N)
  let R := densityRatio (cutR g) N * basic true (feeR g true) κ / densityLimit (cutR g) * base N
  have hR : 0 ≤ R := by
    have hd : 0 < densityLimit (cutR g) := actual.limit_pos _ hv.bounds.1
    have hf : 0 ≤ basic true (feeR g true) κ :=
      mul_nonneg (add_nonneg (feeR_nonneg hv) hk.le) (Real.exp_pos _).le
    have hu : 0 ≤ densityRatio (cutR g) N * base N := by
      rw [ratio_split hN hη]
      exact mul_nonneg hp.le (mul_nonneg (density_nonneg _ _) (density_band_nonneg _ _ _))
    have ht := div_nonneg (mul_nonneg hu hf) hd.le
    unfold R
    exact ht.trans_eq (by ring)
  let U := fun n : ℕ => (marked N a b).filter n.Coprime
  let F := fun n : ℕ => oddTotientMass (WangS7.hbMax k) (subline N η g (marked N a b) B n)
  have hrow (n : ℕ) : F n * (N:ℝ) ≤ marginal a b N * R := by
    have hsU : U n ⊆ marked N a b := filter_subset _ _
    let P : ℕ → ℝ := fun _ => ∑ q ∈ U n, phiW q
    have hP : 0 ≤ P N := sum_nonneg (phi_nn hsU)
    have hQ : P N ≤ marginal a b N :=
      sum_le_sum_of_subset_of_nonneg hsU (fun q hq _ => phi_nn Subset.rfl q hq)
    have hpr := priced_main (P:=P) hN hv hη (V:=1) zero_le_one hP hk hs hr
    have he := (line_values hN hNk ha hg hsU hs.upper hη).1
    let t := tail N η (cutR g) (g+0.000002) true
    calc
      _ = mainValue P 1 N (g+0.000002) B t := by
        change oddTotientMass (WangS7.hbMax k) (line N η g (U n) B) * (N:ℝ) = _
        rw [he]
        unfold mainValue P t
        ring
      _ ≤ 1 * P N * densityRatio (cutR g) N * basic true (feeR g true) κ /
            densityLimit (cutR g) * base N := hpr
      _ = P N * R := by unfold R; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hQ hR
  have hsub : oddRange N ⊆ range N :=
    fun _ hn => mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2
  have hW : (∑ n ∈ oddRange N, W N m n) ≤ V * N / Real.log N :=
    (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ hn _ => W_nn hL (mem_range.mp hn))).trans hb
  have hu : (∑ n ∈ oddRange N, W N m n * F n) * (N:ℝ) ≤
      V * N / Real.log N * (marginal a b N * R) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hW (mul_nonneg (marginal_nn ..) hR))
    rw [sum_mul,sum_mul]
    refine sum_le_sum fun n hn => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrow n) (W_nn hL (mem_range.mp (hsub hn)))
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hu hl.le).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ hl.ne']
  unfold R
  ring

theorem count_of_errors {E : ℝ} (hm : 1/3 < m) (hm' : m ≤ 0.361)
    (ha : 0.3328 ≤ a) (hab : a < b) (hb : b + 0.0003 ≤ m)
    (_hE : 0 ≤ E) (hcost : Budget m E) (hLow : lowBound m) (hHigh : highBound m)
    (hAdm : ∀ η, 0 < η → η < min (cutR (0.5709-b)) (1/10^10) → admissibleLine m a b η) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      L2c07.Ordered.count N [(a,b)] ≤ (1+E) * Real.log (b/a) * feeR (0.5709-b) true + ε := by
  intro ε he
  let g := 0.5709-b
  have hv : ValidR g true := ⟨by unfold g; linarith, by unfold g; linarith, by simp⟩
  have ha' : 0 < a := by linarith
  have hP := marginal_limit ha' hab.le (by linarith)
  have hq : 0 ≤ Real.log (b/a) * feeR g true :=
    mul_nonneg (Real.log_nonneg ((one_le_div ha').mpr hab.le)) (feeR_nonneg hv)
  let δ := (ε/2)/(Real.log (b/a) * feeR g true + 1)
  let V := 1+E+δ
  have hδ : 0 < δ := by unfold δ; positivity
  have hfinal : V * Real.log (b/a) * feeR g true + ε/2 ≤
      (1+E) * Real.log (b/a) * feeR g true + ε := by
    have hx : δ * (Real.log (b/a) * feeR g true + 1) = ε/2 :=
      div_mul_cancel₀ _ (by positivity)
    unfold V
    linarith only [hx,hδ]
  obtain ⟨hz,hz',_,_⟩ := hv.bounds
  have hd : 0 < densityLimit (cutR g) := actual.limit_pos _ hz
  have hr := densityRatio_tendsto hz (hz'.trans (by norm_num))
  have hc := densityRatio_tendsto (by norm_num : (0:ℝ) < 6/1000) (by norm_num)
  obtain ⟨κ,hκ,hmodel⟩ := choose_model true V (feeR g true) upperThree hd hP hr hc (half_pos he)
  obtain ⟨η,hη,hsmall,hs⟩ := small_seed hκ hz
  have hηz := (lt_min_iff.mp hsmall).1.le
  have hrem := join_errors ha hηz (half_pos hκ) hLow hHigh (hAdm η hη hsmall)
  filter_upwards [hmodel,hs,hrem,small_cost_le (half_pos hκ),hcost δ hδ,
    rowR_eventually (by norm_num : (0:ℝ) < 0.000002) hκ hv,sieve_upper hv.1,
    eventually_gt_atTop 1] with N htarget hseed hrem' htiny hweight hprice hup hN hev
  obtain ⟨A,B,hpair⟩ := hseed
  have hL : Level N m := ⟨hN,hm,hm'⟩
  let k := Nat.clog 2 N
  have hNk : N ≤ 2^k := (FIGold.upper_clog_bounds hN).2
  let w := line N η g (marked N a b) B
  let v := subline N η g (marked N a b) B
  have hx := trim hL hev hNk ha (show g = 0.5709-b from rfl) hηz hpair (hup η)
  have hex := expansion (N:=N) (WangS7.hbMax k) w v (W N m)
    (line_size hN hNk (show g = 0.5709-b from rfl) (a:=a) Subset.rfl hpair.upper)
    (line_coprime (a:=a) (b:=b) Subset.rfl hpair.upper g)
    (fun n hn => subline_eq hL hpair.upper hηz hn (marked N a b))
  have hmain := compare_main (V:=V) hL hNk ha (show g = 0.5709-b from rfl)
    hv hηz hκ hpair (hprice η _ le_rfl) (hweight _ (W_support hL))
  have hl := Real.log_pos (by exact_mod_cast hN : (1:ℝ) < N)
  have herr : Real.log N * totalError N k m w ≤ κ/2 * base N :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hl.le).trans (hrem' hev B hpair.upper)
  rw [L2cAlt.count_eq hev]
  refine le_trans ?_ hfinal
  change model true V (feeR g true) (densityLimit (cutR g)) upperThree κ
    (marginal a b N) (densityRatio (cutR g) N) (densityRatio (6/1000) N) ≤ _ at htarget
  refine le_trans ?_ htarget
  rw [div_le_iff₀ (L2cAlt.base_positive hN),model,ite_eq_left rfl]
  rw [hex,mul_add] at hx
  unfold totalError at herr
  unfold v w at hx
  unfold w at herr
  linarith only [hx,hmain,htiny,herr]

end L4Edge
end
