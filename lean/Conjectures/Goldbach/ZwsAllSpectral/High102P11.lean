import Conjectures.Goldbach.ZwsAllSpectral.High102P10

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SpectralChen
namespace Intervals.Rows.Ordered.Cell
open Finset Real
open scoped Classical
variable (c : Cell) {N t : ℕ} {D κ : ℝ} {F : ℕ → ℝ}
open ChenTent.Late
lemma cut_log_three_fourths : log ((3:ℝ)/4) ≤ -0.28768 := by
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<2^17*(3/4)^41)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,log_two_gt_d9]
lemma cut_log_prime (hn : 4 ≤ N) (h : ChenTent.tent (N/4) t ≠ 0) :
    log t ≤ log N-0.28768 := by
  have hh := (ChenTent.in_central hn h).2.2
  have ht : 0 < (t:ℝ) := by
    have hs := ChenTent.tent_support (by omega : 0 < N/4) h
    exact_mod_cast (show 0 < t by omega)
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm := log_le_log ht (show (t:ℝ) ≤ N*(3/4:ℝ) by
    linarith only [show (4:ℝ)*t ≤ 3*N by exact_mod_cast hh])
  rw [log_mul hN.ne' (by norm_num)] at hm
  linarith only [hm,cut_log_three_fourths]
set_option maxHeartbeats 5000000 in
theorem tCutCovered_mass (hn : 4 ≤ N) (hκ : 0 ≤ κ)
    (hfee : log N-0.28768 ≤ κ*c.b) (ht : t ∈ rows .first N c.z)
    {I : Finset Triple} (hi : ∀ i ∈ I, c.Covers N t i) :
    I.card * (tWeight N t / 4) ≤ κ*c.tMass N (N-t) := by
  obtain ⟨ht',_,_⟩ := mem_rows.mp ht
  have hs : I ⊆ c.fiber N (N-t) := fun i h =>
    mem_filter.mpr ⟨(hi i h).1,(hi i h).2.1⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
    (f := c.tDensity N) (fun i _ _ => c.tDensity_nonneg _ _)) hκ)
  rw [← nsmul_eq_mul, ← sum_const,mul_sum]
  refine sum_le_sum fun i h => ?_
  obtain ⟨_,he,hr,hs⟩ := hi i h
  rw [tDensity,hr,hs,he]
  rw [H_row hn ht'.le]
  by_cases hz : ChenTent.tent (N/4) t = 0
  · simp [tWeight,hz]
  have ht₁ := (cut_log_prime hn hz).trans hfee
  have ht₂ := (ChenTent.tent_bounds (by omega : 0 < N/4) t).1
  unfold tWeight
  linarith only [mul_le_mul_of_nonneg_right ht₁ ht₂]
set_option maxHeartbeats 5000000 in
theorem tCutCharge_le (hκ : 0 ≤ κ) (hfee : log N-0.28768 ≤ κ*c.b)
    (hn : 4 ≤ N) (hl : log N ≤ c.b) (ht : t ∈ rows .first N c.z) :
    c.tCharge N t ≤ κ*c.tMass N (N-t) := by
  unfold tCharge
  rw [triples_eq]
  by_cases h : NoMedium (N-t) c.y
  · obtain ⟨I,he,hi⟩ := c.six_orders hl ht h
    have hm := c.tCutCovered_mass hn hκ hfee ht hi
    rw [he] at hm
    simp only [ite_eq_left h,ite_eq_right (c.exclusive h),add_zero]
    norm_num at hm ⊢
    linarith [tWeight_nonneg hn t]
  rw [ite_eq_right h,zero_add]
  by_cases h1 : OneMedium (N-t) c.y
  · obtain ⟨I,he,hi⟩ := c.two_orders hl ht h1
    have hm := c.tCutCovered_mass hn hκ hfee ht hi
    rw [he] at hm
    rw [ite_eq_left h1]
    norm_num at hm ⊢
    linarith
  simpa [h1] using mul_nonneg hκ (c.tMass_nonneg N (N-t))
set_option maxHeartbeats 5000000 in
theorem tCutTest (hκ : 0 ≤ κ) (hfee : log N-0.28768 ≤ κ*c.b)
    (hn : 4 ≤ N) (hl : log N ≤ c.b) (hD : D ≤ ((N/4:ℕ):ℝ))
    (hF : ∀ u, 0 ≤ F u) (ht : c.Target N D F) :
    tTripleWeight N c.z c.y ≤ κ*c.tL N F := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (c.tSum_mass hF N) hκ)
  rw [mul_sum]
  apply sum_le_sum
  intro t h
  by_cases hs : (t:ℝ) ≤ D
  · have hsmall : t ≤ N/4 := by exact_mod_cast hs.trans hD
    rw [tWeight,ChenTent.tent_zero (by omega : 0 < N/4) (Or.inl hsmall)]
    simpa using mul_nonneg hκ (mul_nonneg (c.tMass_nonneg N (N-t)) (hF (N-t)))
  rcases Nat.eq_zero_or_pos (triples c.y (N-t)) with he|hp
  · rw [he,Nat.cast_zero,mul_zero,zero_div]
    exact mul_nonneg hκ (mul_nonneg (c.tMass_nonneg _ _) (hF _))
  rw [ht t h (not_le.mp hs) hp,mul_one]
  exact c.tCutCharge_le hκ hfee hn hl h
end Intervals.Rows.Ordered.Cell
namespace Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (B B_pos V V_pos tripleWeight)
open SpectralChen.Intervals.Rows.Quadratic (starred)
open Real SignedStep
variable {N q k : ℕ} {P : List ℕ} {z key t w : ℝ} {U : Bounds}
namespace MidInput
variable {c : Cell} {C M a ξ : ℝ} (h : MidInput c N P C M)
include h
set_option maxHeartbeats 5000000 in
theorem cut_weighted_triple_bound {κ : ℝ} (hn : 4 ≤ N) (hL : 111 ≤ log N)
    (hκ : 0 ≤ κ) (hfee : log N-0.28768 ≤ κ*c.b)
    (hl : log N ≤ c.b) (hx : ξ ≤ 0.2 * log N)
    (hcover : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hc : Covers (tReflectedSample c N P key C) (M/0.2814) t w [] (P++seven) U)
    (hk : k*w ≤ t) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      κ*(C*v (P ++ seven)*M*(1+(U k).1)/V N c.z) := by
  let F := fun u => prefixMask N (P ++ seven) (residue N u)
  have hpos : ∀ u, 0 ≤ F u := by
    intro u
    simpa only [joint,bits,List.map_nil,List.prod_nil,mul_one,F]
      using residue_nonnegative N u (P++seven) []
  have ht : c.Target N (exp ξ) F := by
    intro t hm ht _
    have hrow := SpectralChen.Intervals.Rows.mem_rows.mp hm
    have hn := hrow.1
    have hp := hrow.2.1
    have hlt : N-t < N := by have := hp.pos; omega
    unfold F
    rw [mask_value _ hlt]
    apply ite_eq_left
    intro p hpr
    refine Or.inr ?_
    rw [Nat.sub_sub_self hn.le]
    intro hd
    have hpt := (Nat.prime_dvd_prime_iff_eq (h.primes p hpr).1 hp).mp hd
    exact ht.not_ge (hpt ▸ hcover p hpr)
  have hN : 0 < (N:ℝ) := by exact_mod_cast h.positive
  have hv := V_pos N c.z
  have hmain := h.mid_reflected_reading hc hk
  rw [tReflection_eq] at hmain
  have hD : exp ξ ≤ ((N/4:ℕ):ℝ) := by
    have h₁ : 7 ≤ exp (log N - ξ) := by
      linarith only [hL,hx,add_one_le_exp (log N-ξ)]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos ξ).le
    rw [←exp_add,show ξ + (log N - ξ) = log N by ring,exp_log hN] at h₂
    have h₃ : (N:ℝ) ≤ 7*((N/4:ℕ):ℝ) := by exact_mod_cast (show N ≤ 7*(N/4) by omega)
    linarith only [h₂,h₃]
  apply (div_le_div_of_nonneg_right (c.tCutTest hκ hfee hn hl hD hpos ht) (B_pos hn _ _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmain hv.le) hκ)
  change κ*c.tL N F / B .first N c.z ≤ κ*(c.tL N F / ((N:ℝ)/6) / V N c.z)
  rw [B]
  exact le_of_eq (by ring)
end MidInput
end Resolvent.Finite
end SpectralChen
namespace SignedReflection
namespace Packets.HalfLine.TFinite
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {z y : ℝ} {N : ℕ}
lemma cut_cap_nonneg (hn : 4 ≤ N) : 0 ≤ log N-log 2 :=
  sub_nonneg.mpr (log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ N by omega)))
set_option maxHeartbeats 5000000 in
private lemma cut_right {X t : ℕ} (hX : 0 < X) (h₁ : 2*X < t) (h₂ : t < 3*X) :
    log t * ChenTent.tent X t ≤ 2*log (2*(X:ℝ)) := by
  have ht : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hx : 0 < (X:ℝ) := by positivity
  have hX' : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hB : 1 ≤ log (2*(X:ℝ)) := by
    have hl := log_le_log (by norm_num : (0:ℝ)<2*2)
      (mul_le_mul_of_nonneg_left hX' (by norm_num : (0:ℝ) ≤ 2))
    rw [log_mul (by norm_num) (by norm_num)] at hl
    linarith only [hl,log_two_gt_d9]
  have hp := log_le_sub_one_of_pos (by positivity : 0 < (t:ℝ)/(2*X))
  rw [log_div ht.ne' (by positivity),
    show (t:ℝ)/(2*X) = ((t:ℝ)/X)/2 by ring] at hp
  have hy : 2 ≤ (t:ℝ)/X := (le_div_iff₀ hx).mpr (by exact_mod_cast h₁.le)
  obtain ⟨hpos,hcap⟩ := ChenTent.tent_bounds hX t
  have hdrop : (t:ℝ)/X-2 ≤ 2-ChenTent.tent X t := by
    rw [ChenTent.tent_right hX h₁.le h₂]
    nlinarith only [sq_nonneg ((t:ℝ)/X-2)]
  have hpay := mul_le_mul_of_nonneg_right hp hpos
  have hgain := mul_le_mul_of_nonneg_left hcap (sub_nonneg.mpr hy)
  have hfall := mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hcap)
  linarith only [hpay,hgain,hfall,hdrop]
set_option maxHeartbeats 5000000 in
theorem t_cap_cut (hn : 4 ≤ N) (t : ℕ) :
    Cell.tWeight N t ≤ 2*(log N-log 2)/3 := by
  let X := N/4
  have hx : 0 < X := by unfold X; omega
  have hX : 0 < (X:ℝ) := by positivity
  have hb : log (2*(X:ℝ)) ≤ log N-log 2 := by
    have hr : (4:ℝ)*X ≤ N := by exact_mod_cast (show 4*X ≤ N by unfold X; omega)
    have hl := log_le_log (by positivity : 0 < 2*(2*(X:ℝ))) (by linarith only [hr] : 2*(2*(X:ℝ)) ≤ N)
    rw [log_mul (by norm_num) (by positivity)] at hl
    linarith only [hl]
  rw [Cell.tWeight,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  change log t * ChenTent.tent X t ≤ _
  by_cases hz : ChenTent.tent X t = 0
  · rw [hz,mul_zero]
    exact mul_nonneg (by norm_num) (cut_cap_nonneg hn)
  have ht := ChenTent.tent_support hx hz
  rcases le_or_gt t (2*X) with h|h
  · have hl := log_le_log (by exact_mod_cast (show 0 < t by omega) : (0:ℝ)<t)
      (by exact_mod_cast h : (t:ℝ) ≤ 2*X)
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul (hl.trans hb) (ChenTent.tent_bounds hx t).2
      (ChenTent.tent_bounds hx t).1 (cut_cap_nonneg hn)
  exact (cut_right hx h ht.2).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
private def tWinsCut (N : ℕ) :=
  (ChenMiddle.middle N).filter (fun n => n.Prime ∧ ChenMiddle.pair (N-n))
private lemma tWinsCut_mem (hn : 4 ≤ N) {n : ℕ}
    (ht : n ∈ rows .first N z) (hw : Cell.tWeight N n ≠ 0)
    (hg : good (N-n)) : n ∈ tWinsCut N := by
  obtain ⟨hl,hp,hc,_⟩ := mem_rows.mp ht
  have hT : ChenTent.tent (N/4) n ≠ 0 := fun h => hw (by simp [Cell.tWeight,h])
  obtain ⟨_,h₁,h₂⟩ := ChenTent.in_central hn hT
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,h₁,h₂,hc⟩,hp,?_⟩
  rcases good_imp hg with h|⟨p,q,hp,hq,_,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨p,q,hp,hq,h⟩
set_option maxHeartbeats 5000000 in
theorem tNet_to_count_cut (hn : 4 ≤ N) (hc : 1 ≤ z ∧ z ≤ y ∧ (N:ℝ) ≤ z*y^3) :
    tS N z 1 - tDebit N z y - Cell.tTripleWeight N z y ≤
      (ChenMiddle.count N:ℝ) * (2*(log N-log 2)/3) := by
  have hL := cut_cap_nonneg hn
  let r := rows .first N z
  calc
    _ ≤ ∑ n ∈ r, if n ∈ tWinsCut N then 2*(log N-log 2)/3 else 0 := by
      rw [tS,tDebit_exact,Cell.tTripleWeight,← sum_sub_distrib,← sum_sub_distrib]
      refine sum_le_sum fun n h => ?_
      simp only [one_dvd,ite_true]
      have hw := Cell.tWeight_nonneg hn n
      by_cases hu : n ∈ tWinsCut N
      · rw [ite_eq_left hu]
        apply le_trans _ (t_cap_cut hn n)
        exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
      rw [ite_eq_right hu]
      by_cases h0 : Cell.tWeight N n = 0
      · simp [h0]
      have hh : 2 ≤ ordinary .first N z y (N-n) +
          extra .first y (N-n) := by
        by_contra! hbad
        exact hu (tWinsCut_mem hn h h0 (positive_row hc h hbad))
      simp only [extra,loss,reduceCtorEq,false_and,ite_false,add_zero] at hh
      have hh' : (2:ℝ) ≤ (ordinary .first N z y (N-n):ℝ) +
          (triples y (N-n):ℝ) := by exact_mod_cast hh
      linarith only [mul_le_mul_of_nonneg_left hh' hw]
    _ ≤ _ := by
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      have hs : r.filter (· ∈ tWinsCut N) ⊆ tWinsCut N := fun _ h => (mem_filter.mp h).2
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
theorem tNet_to_count_cut6931 (hn : 4 ≤ N)
    (hc : 1 ≤ z ∧ z ≤ y ∧ (N:ℝ) ≤ z*y^3) :
    tS N z 1 - tDebit N z y - Cell.tTripleWeight N z y ≤
      (ChenMiddle.count N:ℝ) * (2*(log N-0.6931)/3) := by
  exact (tNet_to_count_cut hn hc).trans (mul_le_mul_of_nonneg_left
    (by linarith only [log_two_gt_d9]) (Nat.cast_nonneg _))
end Packets.HalfLine.TFinite
namespace Reciprocal.S09.Finer
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open ChenTent.Late.Edge (feeAt feeAt_pos priceCode)
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
def ratioFee (b : Bool) : ℝ := if b then 1.00015 else 1.00126
def scaler (b : Bool) (N : ℕ) (c : Cell) := if b then scale12 N c else scaleLow N c
def normal (z : OpeningGroup) : OpeningGroup := { z with G := z.G-824, b := 6*z.b }
lemma fee_pos (H : ℕ) : 0 < feeAt H := lt_of_lt_of_le (by norm_num) (feeAt_pos H)
variable {b : Bool}
structure Scene (b : Bool) (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 111 ≤ log N
  limited : log N ≤ 150
  top : c.b = log N
  width : c.h = 1/64
  start : 0.091 * log N ≤ c.Z
  stop : c.Z ≤ 0.092 * log N
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.126 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
  above : 17 ≤ ξ
  small : b = false → log N ≤ 124
  high : b = true → 136 ≤ log N
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ 1.301 := by
  have hL := d.large
  have ha : 9.875 ≤ 0.091*log N := by linarith
  have hb : 0.091*log N ≤ log N/3 := by linarith
  have h₁ := S09.t2_grid G ha hb
    (c.short N) (by
      intro p hp
      obtain ⟨hpr,hz,hu⟩ := ChenTent.Late.Edge.short_interval c d.top d.start
        (by linarith [d.floor,d.width]) hp
      have hp₀ : (0:ℝ) < p := by exact_mod_cast hpr.pos
      exact ⟨hpr,((lt_log_iff_exp_lt hp₀).mp hz).le,(log_le_iff_le_exp hp₀).mp hu⟩)
  have h₂ : log (log N/3 / (0.091*log N)) ≤ 1.299 := by
    rw [log_le_iff_le_exp (div_pos (by linarith) (by linarith))]
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.299) 9)
    rw [div_le_iff₀ (by linarith)]
    norm_num [Finset.sum_range_succ,Nat.factorial]
    linarith
  unfold Fourier.mass
  linarith only [h₁,h₂]
set_option maxHeartbeats 5000000 in
lemma input (G : GRH) {H : ℕ} (hh : log N ≤ H) : MidInput c N (P ξ) (scaler b N c) (feeAt H) := by
  have hL := d.large
  have hn : 0 < N := by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [hL]); omega
  have hz : 9.875 ≤ c.Z := by linarith [d.start]
  have hcut : 2 ≤ c.z := cut_big hz
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have hm : c.Z ≤ ξ := by linarith [d.early,d.stop]
  have hw : ξ ≤ c.Y-c.h := by linarith [d.floor,d.late]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => Grid.mem_P_seven hξ
  refine ⟨hn,by linarith,by linarith [d.top],feeAt_pos H,hcut,hm.trans hw,
    by linarith [d.top,d.floor,d.width],P_seven_nodup ξ,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,?_,?_,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Grid.v_lower G hξ) (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [d.late,hL]
  · cases b
    · exact S09.scaleLow_pos G c hz N
    · exact S09.scale12_pos G c (by linarith only [d.start,d.high rfl]) N
  · rw [mul_comm]
    exact ChenTent.Late.Edge.edge_price G hL d.limited hh c d.top d.start d.floor
  · cases b
    · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
    · exact reflected_survival12 d.top.ge (by linarith only [d.start,d.high rfl]) (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
end Scene
end Reciprocal.S09.Finer
end SignedReflection
section
open SignedReflection.Reciprocal.S09.Near (tr)
section
section
noncomputable section
namespace SignedReflection.Reciprocal.S09.Finer
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open ChenTent.Late.Edge (feeAt feeAt_pos priceCode)
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
variable {b : Bool}
def ratioCode (b : Bool) : ℕ := if b then 100015 else 100126
lemma m_repr (H : ℕ) : (priceCode H:ℝ) = feeAt H * 100000 := by
  unfold feeAt; ring
lemma ratio_repr (b : Bool) : (ratioCode b:ℝ) = ratioFee b * 100000 := by
  cases b <;> norm_num [ratioFee,ratioCode]
def discount (b : Bool) : ℝ := if b then 0.998083 else 0.99768
lemma discount_nonneg (b : Bool) : 0 ≤ discount b := by cases b <;> norm_num [discount]
lemma gain (d : Scene b N c ξ) : log N - 0.28768 ≤ discount b * c.b := by
  cases b
  · norm_num [discount]
    linarith only [d.top,d.small rfl]
  · norm_num [discount]
    linarith only [d.top,d.limited]
set_option maxHeartbeats 5000000 in
lemma fee_weight {M A : ℝ} (d : Scene b N c ξ) (G : GRH) (hm : 0 ≤ M) (ha : 0 ≤ A) :
    discount b * (scaler b N c * v (P ξ ++ seven) * M * (1+A) / V N c.z) ≤
      ratioFee b*M*c.Z/ξ*(1+A) := by
  have hz : 9.875 ≤ c.Z := by linarith only [d.start,d.large]
  have hξ := d.above
  have hp : 0 ≤ M*c.Z/ξ*(1+A) := by
    have hx : 0 ≤ ξ := by linarith
    have hy : 0 ≤ c.Z := by linarith
    positivity
  cases b
  · apply (mul_le_mul_of_nonneg_left (S09.scaleLow_ratio G c hz hξ hm ha N)
      (discount_nonneg false)).trans
    norm_num [discount,ratioFee]
    simp only [div_eq_mul_inv] at hp ⊢
    linarith only [hp]
  · have hz₁ : 12 ≤ c.Z := by linarith only [d.start,d.high rfl]
    have h₁ : S09.scale12 N c * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
        1.00206*M*c.Z/ξ*(1+A) :=
      S09.scale_relative_deep (a:=1.00011) (b:=1.00206) (e:=0.001934)
        G c hz₁ hξ hm ha N (by norm_num) (by norm_num) (Ratio.Cut.ratio12 G hz₁ hξ)
    apply (mul_le_mul_of_nonneg_left h₁ (discount_nonneg true)).trans
    norm_num [discount,ratioFee]
    simp only [div_eq_mul_inv] at hp ⊢
    linarith only [hp]
def Adequate (b : Bool) (N : ℕ) (z : OpeningGroup) : Prop :=
  ∀ {c : Cell} {ξ : ℝ}, Scene b N c ξ → c.b ≤ z.H →
    ∃ u : ℝ, Rate c z.H u ∧ u*val z.m ≤ (feeAt z.H)
set_option maxHeartbeats 5000000 in
theorem adequate_low (hn : (if b then 80000 else 81400)*z.m ≤ priceCode z.H*S) :
    Adequate b N z := by
  intro c ξ d h
  have hl := d.large
  have hs := d.top
  have ht : ∀ u : ℕ, c.T5 u 0.288 2.17 := by
    refine c.tight_low_T5_strong ChenTent.lines.complete d.width ?_ ?_ ?_
    · unfold Cell.lo; linarith [d.floor]
    · unfold Cell.U; linarith [d.ceil,d.stop]
    · unfold Cell.hi Cell.U Cell.lo; linarith [d.floor,d.width,d.start]
  cases b
  · refine ⟨0.814,Rate.cut_wide (by linarith only [h,hs,hl]) ht,?_⟩
    have he : (81400:ℝ)*z.m ≤ priceCode z.H*S := by
      exact_mod_cast (show 81400*z.m ≤ priceCode z.H*S from hn)
    rw [m_repr] at he
    rw [val,←mul_div_assoc,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
  · refine ⟨0.8,Rate.cut_wide_122 (by linarith only [h,hs,d.high rfl]) ht,?_⟩
    have he : (80000:ℝ)*z.m ≤ priceCode z.H*S := by
      exact_mod_cast (show 80000*z.m ≤ priceCode z.H*S from hn)
    rw [m_repr] at he
    rw [val,←mul_div_assoc,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma foundation (G : GRH) (e : Entry r (normal z)) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.301 ≤ val z.W) :
    PriceInput c N (P ξ) ξ r.time z.H (val z.W) ((normal z).G/z.d) 0.1 (feeAt z.H) := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  refine PriceInput.of_grh (H:=(z.H:ℝ)) (G:=((normal z).G:ℝ)/z.d) (m:=0.1) (M:=feeAt z.H) G.complete (by linarith) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width ?_ ?_ ?_ ?_ (by norm_num) (by linarith only [feeAt_pos z.H])
  · unfold Cell.lo; linarith [d.floor]
  · unfold Cell.U; linarith [d.top,d.ceil,d.stop]
  · unfold Cell.hi Cell.U Cell.lo; linarith [d.top,d.width,d.floor,d.start]
  · change ((normal z).G:ℝ)/z.d ≤ (r.lo:ℝ)/256-c.b+2*c.Y
    have hg := e.gap
    change ((normal z).G:ℝ)/z.d ≤ _ at hg
    linarith only [hg,d.top,hu,hy]
end Scene
end SignedReflection.Reciprocal.S09.Finer
end
end
end
section
section
noncomputable section
namespace SignedReflection.Reciprocal.S09.Finer
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open ChenTent.Late.Edge (feeAt feeAt_pos priceCode)
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
variable {b : Bool}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem adjusted {R : ℕ} (G : GRH) (e : Entry r (normal z))
    (hv : z.valid = true) (hi : z.certificate = true) (hd : z.K ∣ 32) (hz : z.d = 256)
    (ha : accept z true (depth z) R = true)
    (hle : t ≤ R) (hp : pays (Grid.extra z.K t) = true) (hk : r.k z < z.n)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (d : Scene b N c ((t:ℝ)/z.K))
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.301 ≤ val z.W) (hpay : Adequate b N z) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      ratioFee b*(feeAt z.H)*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 17 ≤ (t:ℝ)/z.K := d.above
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hN : log N ≤ (z.H:ℝ) := hu.trans (show (r.hi:ℝ)/128 ≤ z.H from e.hi)
  have h := d.input G hN
  have hg : (z.G:ℝ)/z.d ≤ (↑(normal z).G:ℝ)/z.d + 3.21875 := by
    have hs : (z.G:ℝ) ≤ (↑(normal z).G:ℝ)+824 := by
      exact_mod_cast (show z.G ≤ (normal z).G+824 by unfold normal; simp; omega)
    rw [hz,Nat.cast_ofNat]
    linarith only [hs]
  have p := d.foundation G e hl hu hy hS
  obtain ⟨u,hr,hM⟩ := hpay d p.height
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (scaler b N c)) ((feeAt z.H)/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (z.initial true)) :=
    spaced_reflected_head h p G (by linarith only [d.large,d.top,d.ceil])
      (by linarith only [d.large,d.start]) hg hr e.hm hM (SpectralChen.Lanes.split hx)
      (z.reflected_receipt hv (OpeningGroup.tables hi) (OpeningGroup.head_ok hi true).1)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [hN,hl]
  have htrans := SpectralChen.Lanes.transfer (ref := true) G hv hi hd hx (r:=t) rfl ht
    ha hle hp (div_pos (fee_pos z.H) (by norm_num) : (0:ℝ) < (feeAt z.H)/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.cut_weighted_triple_bound hn d.large (discount_nonneg b) (gain d) d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (fee_weight d G (fee_pos z.H).le (val_nonneg _))
end SignedReflection.Reciprocal.S09.Finer
end
end
end
end
namespace SignedReflection.Reciprocal.S09.Finer
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open ChenTent.Late.Edge (feeAt feeAt_pos priceCode)
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def limitCost (strong : Bool) : ℕ := if strong then 9932800 else 9999630
def paid (D X A Z K T H : ℕ) (strong : Bool) : Bool :=
  decide (10000000*(2*D*S+X)*(1000*128*T) + 2*ratioCode strong*priceCode H*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(1000*128*T))
theorem cost {D X A Z K T H : ℕ} {b : Bool} (_hk : 0 < K) (ht : 0 < T)
    (hb : paid D X A Z K T H b = true) :
    val D + units X / 2 +
      ratioFee b*feeAt H*((Z:ℝ)/128)/((T:ℝ)/K)*(1+val A) ≤
      (limitCost b:ℝ)/10000000 := by
  rw [paid, decide_eq_true_eq] at hb
  have hc : (10000000:ℝ)*(2*D*S+X)*(1000*128*T) + 2*(ratioCode b:ℝ)*priceCode H*S*Z*K*((S:ℝ)+A)
      ≤ 2*(limitCost b:ℝ)*(S:ℝ)^2*(1000*128*T) := by exact_mod_cast hb
  rw [m_repr,ratio_repr] at hc
  have hs := SpectralChen.Lanes.positive
  unfold units val
  field_simp
  linarith only [hc]
open SignedReflection.Packets.HalfLine.TFinite
def claim (b : Bool) (N : ℕ) : Prop :=
  if b then (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
  else 0 < ChenMiddle.count N
set_option maxHeartbeats 5000000 in
theorem lower {b : Bool} (hn : 4 ≤ N) (d : Scene b N c ξ)
    (h : (1-(limitCost b:ℝ)/10000000 - 0.00000427)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*(log N-0.6931)/3)) : claim b N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [d.large]
  have hz : 9.875 ≤ c.Z := by linarith only [d.start,d.large]
  have hv : 0.738 / c.Z ≤ V N c.z := Grid.V_lower ChenTent.lines hz N
  rw [div_le_iff₀ (by linarith only [hz])] at hv
  have hv' : 0.738 ≤ V N c.z * (0.092*log N) :=
    hv.trans (mul_le_mul_of_nonneg_left d.stop (V_pos _ _).le)
  cases b
  · change 0 < ChenMiddle.count N
    have hp := B_pos hn .first c.z
    by_contra! hh
    have e : ChenMiddle.count N = 0 := by omega
    rw [e, Nat.cast_zero,zero_mul] at h
    norm_num [limitCost] at h
    linarith only [h,hp]
  · change (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
    have h₀ := mul_le_mul_of_nonneg_left
      (show log N-0.6931 ≤ 0.99538 * log N by linarith only [d.limited])
      (Nat.cast_nonneg (α:=ℝ) (ChenMiddle.count N))
    have h₁ : (1-(limitCost true:ℝ)/10000000 - 0.00000427)*B .first N c.z ≤
        (ChenMiddle.count N:ℝ)*(2*0.99538*log N/3) := by linarith only [h,h₀]
    rw [Rows.B] at h₁
    norm_num [limitCost] at h₁
    apply (div_lt_iff₀ (by positivity : 0 < 74*(log N)^2)).mpr
    linarith only [mul_le_mul_of_nonneg_left hv' hn'.le,
      mul_le_mul_of_nonneg_right h₁ hl.le,hn']
end
section
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item tr reaches reaches_spec)
section
def height (z : OpeningGroup) : ℕ := (193*z.H+263)/80
lemma height_upper (h : 0 < z.H) : height z ≤ 6*z.H := by
  unfold height; omega
lemma height_lower (z : OpeningGroup) : 2.4125 * (z.H:ℝ) + 2.3 ≤ height z := by
  have he : 193*z.H+184 ≤ 80*height z := by unfold height;omega
  have hh : 193*(z.H:ℝ)+184 ≤ 80*height z := by exact_mod_cast he
  linarith only [hh]
def accepts (z : OpeningGroup) (L R : ℕ) :=
  decide (z.K ∣ 32 ∧ 1301*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) &&
  (normal z).valid && z.valid && z.certificate && TFlex.verified z (height z) &&
  TFlex.accept z (height z) (depth z) L && accept z true (depth z) R
def shape (b : Bool) (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 111*128 ≤ r.lo ∧ r.hi ≤ 150*128 ∧ 91*r.hi ≤ 1000*r.iz ∧ 1000*r.iz ≤ 92*r.lo ∧
      r.hi+6 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 63*r.hi*z.K ≤ 500*128*t ∧ 5*128*t ≤ r.lo*z.K ∧
      17*z.K ≤ t ∧ (b = false → r.hi ≤ 124*128) ∧ (b = true → 136*128 ≤ r.lo))
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (TFlex.minus r z (height z)) (TFlex.debit r z (height z)) (tr z (r.k z) t) r.iz z.K t z.H b
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  chkAux it.1 (normal z) && Finer.shape b z it.1 it.2 L R &&
  pays (Grid.extra z.K (it.1.lower z)) && pays (Grid.extra z.K it.2) &&
  antiCheck z.n (TFlex.one it.1 z (height z)) && receipt z it.1 it.2 b
def validBook (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  accepts z L R && reaches (128*z.H) (128*z.lo) xs && xs.all (rowCheck z L R b)
end
section
variable {L R i j : ℕ} {x y : Pair} {b : Bool} {xs ys : List Item}
def prJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt false,depth z,z.K,TFlex.initial z (height z)⟩
def localRead (z : OpeningGroup) (L R : ℕ) (b : Bool) (r : Row) (t : ℕ) (a d : Pair) :=
  chkAux r (normal z) && Finer.shape b z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t z.H b
def resumeCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (i : ℕ) (x : Pair)
    (j : ℕ) (y : Pair) (xs : List Item) :=
  xs.all fun p =>
    let r := p.1
    let t := p.2
    decide (i ≤ (prJob z).len (r.lower z) ∧ j ≤ (job z true).len t) &&
      localRead z L R b r t ((prJob z).resume i x (r.lower z))
        ((job z true).resume j y t)
def RowsOK (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  xs.all (rowCheck z L R b) = true
theorem restart (hp : (prJob z).Point i x) (hq : (job z true).Point j y)
    (hv : resumeCheck z L R b i x j y xs = true) :
    RowsOK z L R b xs := by
  apply List.all_eq_true.mpr
  rintro ⟨r,t⟩ h
  have ha := List.all_eq_true.mp hv (r,t) h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨hi,hj⟩,hr⟩ := ha
  rw [hp.finish hi,hq.finish hj] at hr
  exact hr
theorem RowsOK.join (f : RowsOK z L R b xs) (g : RowsOK z L R b ys) :
    RowsOK z L R b (xs ++ ys) := by
  rw [RowsOK, List.all_append, Bool.and_eq_true]
  exact ⟨f,g⟩
theorem RowsOK.entire (f : RowsOK z L R b xs)
    (hp : (prJob z).Point ((prJob z).len L) x)
    (hq : (job z true).Point ((job z true).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 1301*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) = true)
    (hn : (normal z).valid = true) (hv : z.valid = true) (hc : z.certificate = true) (hc' : TFlex.verified z (height z) = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hs,hn⟩,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
end
end SignedReflection.Reciprocal.S09.Finer
namespace SpectralChen
namespace Intervals.Rows.Ordered.Cell
open Finset Real MeasureTheory ChenTent.Late SpectralChen.Intervals.Fourier
variable (c : Cell) {D J B₁ : ℝ} {N R d : ℕ}
theorem tResidueTarget_eq (N R d : ℕ) (τ : ℝ) :
    c.tIntegrand N (residue R d) τ =
      (c.rectangle N τ).original R d * tTransform N τ := by
  simp only [tIntegrand,sample,sum_product,Rectangle.original,rectangle,sum_mul]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  dsimp only [multiplier,prod,tWave,residue]
  simp only [Nat.cast_mul,mellin_mul,Complex.ofReal_mul,apply_ite Complex.ofReal]
  split_ifs <;> push_cast <;> ring
set_option maxHeartbeats 5000000 in
theorem tIntegrated_target (ha : Band (alpha N)) (hn : 0 < N) (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : R.Coprime d) {K : ℝ → ℝ} (hk : ∀ τ, 0 ≤ K τ)
    (ht : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ K τ)
    (hi : Integrable (fun τ => K τ ^ 2 * ‖tTransform N τ‖)) :
    |c.tL N (residue R d) - c.tL N (reference d)| ≤
      c.b / 4 * c.cost N d * tEnergy N K := by
  let F := residue R d - reference d
  have he : c.tL N F = c.tL N (residue R d) - c.tL N (reference d) := by
    simp only [tL,F,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have hτ (τ : ℝ) : c.tIntegrand N F τ =
      ((c.rectangle N τ).original R d - (c.rectangle N τ).main d) * tTransform N τ := by
    rw [sub_mul,← c.tResidueTarget_eq,← c.tReference_eq N d τ (c.long_unit hD hY hd)]
    simp only [tIntegrand,F,multiplier,Pi.sub_apply,mul_sub,Complex.ofReal_sub,
      sub_mul,sum_sub_distrib]
  have hpt (τ : ℝ) : ‖c.tIntegrand N F τ‖ ≤ c.cost N d * (K τ ^ 2 * ‖tTransform N τ‖) := by
    rw [hτ τ,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (c.actual_target hz hD hY hd hc τ (hk τ) (ht τ)) (norm_nonneg _)
  have hi' := norm_integral_le_of_norm_le (hi.const_mul (c.cost N d))
    (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul] at hi'
  have hb := c.bpos
  rw [← he,← Real.norm_eq_abs,← Complex.norm_real,c.tL_mellin (tConvergence_of hn ha),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),norm_smul,
    Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi'
    (by positivity : (0:ℝ) ≤ 1/(2*π))) (by positivity : 0 ≤ c.b / 4)).trans_eq ?_
  unfold tEnergy
  ring
set_option maxHeartbeats 5000000 in
theorem tT8_T9_target (c : Cell) {D J B₁ C : ℝ} (ha : Band (alpha N)) (hn : 0 < N)
    (hz : 2 ≤ c.z) (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h))
    (hd : d ∣ P D) (hc : R.Coprime d) (hj : 0 ≤ J) (hb : 0 ≤ B₁) (ht : c.T5 d J B₁)
    (hL : 30*J ≤ C) (hC : B₁+J*log d ≤ C) :
    |c.tL N (residue R d) - c.tL N (reference d)| ≤
      c.b / 4 * c.cost N d * ((√(N:ℝ)*2) * Moment.price C J) := by
  have hp : 0 ≤ C := le_trans (add_nonneg hb (mul_nonneg hj (log_natCast_nonneg d))) hC
  have he := tKernel_energy_two ha hn hj hL
  have hl : ∀ τ, ∀ f ∈ d.divisors.erase 1, ∀ χ ∈ primitives f,
      ‖twist c.long (c.smooth τ) χ‖ ≤ Moment.major C J τ := by
    intro τ f hf χ hχ
    have hfd := Finset.mem_erase.mp hf
    have hd0 := (Nat.mem_divisors.mp hfd.2).2
    have hf0 : 0 < (f:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hfd.2
    have hfd' := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Nat.dvd_of_mem_divisors hfd.2)
    have hlog := log_le_log hf0 (by exact_mod_cast hfd' : (f:ℝ) ≤ d)
    refine (ht τ f hf χ hχ).trans ?_
    rw [log_mul hf0.ne' (by positivity),Moment.major]
    linarith only [hC,mul_le_mul_of_nonneg_left hlog hj]
  refine (c.tIntegrated_target ha hn hz hD hY hd hc (Moment.major_pos hp hj) hl he.1).trans ?_
  have := c.bpos
  exact mul_le_mul_of_nonneg_left he.2 (by unfold cost; positivity)
end Intervals.Rows.Ordered.Cell
namespace Resolvent.Finite.Central3
section
open SpectralChen.Intervals.Rows.Ordered
section
open Real Finset SignedStep
open Middle (other sample_three three_residue three_reference)
variable {c : Cell} {N d u : ℕ} {P J : List ℕ}
set_option maxHeartbeats 5000000 in
theorem three_trace (hz : 3 ≤ c.z) (hy : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hnd : (3::J).Nodup) (hJ : 3::J ⊆ P ++ seven)
    (hp : ∀ p ∈ 3::J, Nat.Prime p) (ha : ∀ p ∈ 3::J, ¬p ∣ N) :
    restrictBy (tReflection c N - tReflectedRef c N P) (prefixMask N [3]) (bits N J) =
      (c.tL N (Cell.residue (other N J.prod) (3*J.prod)) -
        c.tL N (Cell.reference (3*J.prod))) / ((N:ℝ)/6) := by
  have hd := head_coprime Nat.prime_three (List.nodup_cons.mp hnd).1
    (fun p hm => hp p (List.mem_cons_of_mem 3 hm))
  have hsub : J ⊆ 3::J := fun _ h => List.mem_cons_of_mem _ h
  have he : (fun ω => prefixMask N [3] ω * bits N J ω) = bits N J - bits N (3::J) := by
    funext ω
    simp only [prefixMask,extend,bits,List.map_cons,List.prod_cons,Pi.sub_apply]
    ring
  rw [restrictBy_apply,he,map_sub,tReflected_trace hP (List.nodup_cons.mp hnd).2
    (List.Subset.trans hsub hJ) (fun p hm => hp p (hsub hm)) (fun p hm => ha p (hsub hm)),
    tReflected_trace hP hnd hJ hp ha, List.prod_cons,← sub_div]
  congr 1
  simp only [Cell.tL,← sum_sub_distrib]
  refine sum_congr rfl fun a h => ?_
  have hu := sample_three hz hy h
  rw [← three_residue (ha 3 List.mem_cons_self) hd hu]
  linarith only [congrArg (fun x : ℝ => c.tDensity N a * x) (three_reference hd hu)]
end
section
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset
def moment (u : ℝ) := 2 * Moment.price (max 8640 (2170+144*u) / 1000) 0.288
def kernel (c : Cell) (N : ℕ) (H S u : ℝ) (d : ℕ) :=
  (3*H/(2*√(N:ℝ))) * moment u * (√S + √(2*exp (c.b-2*c.Y)/d))
def debit (H S G m u y : ℝ) :=
  1.00001 * (1.5 * H / m * moment u) * (√S*exp (-y) + √2 * exp (-(G+y)/2))
variable {c : Cell} {N d : ℕ} {H G S M m t u : ℝ}
theorem moment_nonneg (_hu : 0 ≤ u) : 0 ≤ moment u := by
  unfold moment Moment.price
  positivity
set_option maxHeartbeats 5000000 in
theorem kernel_cost (c : Cell) (N : ℕ) (S : ℝ) (hH : 0 ≤ H) (hu : 0 ≤ u) :
    ModulusCost (kernel c N H S u) := by
  have h := moment_nonneg hu
  have hb : 0 ≤ 3*H / (2*√(N:ℝ)) * moment u := by positivity
  have hr (p d : ℕ) : √(2*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ)) =
      √(2*exp (c.b-2*c.Y)/d) / √p := by
    have he : 2*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ) = (2*exp (c.b-2*c.Y)/d)/p := by
      simp [Nat.cast_mul,div_eq_mul_inv,mul_assoc]
    rw [he,Real.sqrt_div (by positivity)]
  constructor
  · intro d
    unfold kernel
    positivity
  · intro p d hp
    have hp' : 1 ≤ √p := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
    unfold kernel
    rw [hr]
    apply mul_le_mul_of_nonneg_left _ hb
    exact add_le_add le_rfl (div_le_self (sqrt_nonneg _) hp')
  · intro p d hp
    unfold kernel
    rw [hr,mul_left_comm (g p)]
    apply mul_le_mul_of_nonneg_left _ hb
    have hg := mul_le_mul_of_nonneg_right (pay_root hp) (sqrt_nonneg (2*exp (c.b-2*c.Y)/d))
    rw [one_div,inv_mul_eq_div] at hg
    linarith only [hg,mul_le_mul_of_nonneg_right (g_pos hp).2.le (sqrt_nonneg S)]
set_option maxHeartbeats 5000000 in
theorem kernel_payment {y : ℝ} (hn : 0 < N) (hd : 0 < d) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (ht : t ≤ log N/2) (hm : 0 < m) (hM : m ≤ M)
    (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d) :
    1.00001 * (d * kernel c N H S u d / M) ≤ debit H S G m u y := by
  obtain ⟨ha,hb⟩ := root_saving hn hd ht hg hk
  have hV := moment_nonneg hu
  have hmul := add_le_add (mul_le_mul_of_nonneg_left ha (sqrt_nonneg S))
    (mul_le_mul_of_nonneg_left hb (sqrt_nonneg (2:ℝ)))
  have hc := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (show 0 ≤ 1.5*H by positivity) hm hM) hV
  unfold debit kernel
  rw [mul_div_assoc 2 (exp _),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hmul
    (by positivity) (by positivity))
  exact le_of_eq (by ring)
open SpectralChen.Intervals SmoothingLimit
set_option maxHeartbeats 5000000 in
theorem kernel_T9 {R : ℕ} (hL : 42 ≤ log N) (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : R.Coprime d)
    (ht : c.T5 d 0.288 2.17) (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ u/2)
    (hsp : spacing (c.short N) c.Q ≤ 2*exp ((spacedCell c).b-2*(spacedCell c).Y)) :
    |c.tL N (Cell.residue R d) - c.tL N (Cell.reference d)| / ((N:ℝ)/6) ≤
      kernel (spacedCell c) N H S u d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  have hu : 0 ≤ u := by linarith only [hd',log_natCast_nonneg d]
  have hmin : (30:ℝ) * 0.288 ≤ max 8640 (2170+144*u) / 1000 := by
    linarith only [le_max_left (8640:ℝ) (2170+144*u)]
  have hmax : (2.17:ℝ) + 0.288*log d ≤ max 8640 (2170+144*u) / 1000 := by
    linarith only [le_max_right (8640:ℝ) (2170+144*u),hd']
  have hm := c.tT8_T9_target (ChenTent.Late.band (spaced_large hn hL)) hn hz
    hD hY hd hc (by norm_num) (by norm_num) ht hmin hmax
  have hcost : c.cost N d ≤ √S + √(2*exp ((spacedCell c).b-2*(spacedCell c).Y)/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right hsp
      (by positivity : (0:ℝ) ≤ d))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * √S * √(2*exp ((spacedCell c).b-2*(spacedCell c).Y)/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * moment u * c.cost N d
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    unfold moment
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₃ := moment_nonneg hu
  exact mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) h₃)
    hcost h₁ (by positivity)
end
section
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep
structure Plan (c : Cell) (N : ℕ) (P : List ℕ) (ξ t H S G m M : ℝ) : Prop where
  length : 42 ≤ log N
  height : c.b ≤ H
  within : log N ≤ c.b
  time : t ≤ log N / 2
  upper : 2 ≤ exp ξ
  width : ξ ≤ c.Y-c.h
  range : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ
  short : Fourier.mass (c.short N) ≤ S
  long : ∀ d : ℕ, c.T5 d 0.288 2.17
  gap : G ≤ t-(spacedCell c).b+2*(spacedCell c).Y
  positive : 0 < m
  lower : m ≤ M
  z3 : 3 ≤ c.z
  spacing : Fourier.spacing (c.short N) c.Q ≤ 2*exp ((spacedCell c).b-2*(spacedCell c).Y)
open Middle (other other_coprime rest mask_split)
section
variable {c : Cell} {N : ℕ} {P I J A K : List ℕ} {ξ t H S G m M w C key u : ℝ}
variable (h : MidInput c N P C M) (r : Plan c N P ξ t H S G m M)
include h r
set_option maxHeartbeats 5000000 in
theorem cost (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ u/2)
    {L : List ℕ} (hl : L.Nodup) (hL : L ⊆ A ++ I)
    {R : ℕ} (hc : R.Coprime L.prod) :
    |c.tL N (Cell.residue R L.prod) - c.tL N (Cell.reference L.prod)| / ((N:ℝ)/6) ≤
      kernel (spacedCell c) N H S u L.prod := by
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hp : ∀ p ∈ A ++ I, Nat.Prime p := fun p hm => (h.primes p (hs.subset hm)).1
  have hsub := List.Subset.trans hL hs.subset
  have hpr := fun p hm => hp p (hL hm)
  have hprod : L.prod ∣ (A ++ I).prod := by
    obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hl hL)
    rw [← hk.prod_eq]
    exact hj.prod_dvd_prod
  have hb : log L.prod ≤ u/2 := by
    have hle := Nat.le_of_dvd (list_primes_pos hp) hprod
    have hlp := list_primes_pos hpr
    have h₁ := list_primes_pos (J:=A) fun p hm => hp p (by simp [hm])
    have h₂ := list_primes_pos (J:=I) fun p hm => hp p (by simp [hm])
    have hl' := log_le_log (Nat.cast_pos.mpr hlp) (Nat.cast_le.mpr hle)
    rw [List.prod_append,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl'
    linarith only [hl',ht]
  have hdiv : L.prod ∣ Cell.P (exp ξ) := by
    have e : L.prod = ∏ p ∈ L.toFinset, p := by
      clear * - hl
      induction L with
      | nil => simp
      | cons p L ih =>
        obtain ⟨h,hn⟩ := List.nodup_cons.mp hl
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using h),ih hn]
    rw [e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hsub (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  exact kernel_T9 r.length h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc (r.long _) r.short r.height hb r.spacing
set_option maxHeartbeats 5000000 in
theorem product_cost (he : P ++ seven = J ++ (I ++ K)) (ha : A.Sublist J)
    (ht : log A.prod + log (I ++ K).prod ≤ u/2) (hK : K = [] ∨ K = [3]) :
    ProductBound N (restrictBy (tReflection c N - tReflectedRef c N P) (prefixMask N K))
      (A ++ I) (kernel (spacedCell c) N H S u) := by
  have hs : (A ++ I ++ K).Sublist (P ++ seven) := by
    rw [he,List.append_assoc]
    exact ha.append (List.Sublist.refl _)
  have hp := fun p hm => (h.primes p (hs.subset hm)).1
  intro L hd hl ha'
  have hc : N.Coprime L.prod := list_coprime fun p hm =>
    ((hp p (List.mem_append_left _ (hl hm))).coprime_iff_not_dvd.mpr (ha' p hm)).symm
  have hsub : L ⊆ A ++ (I ++ K) := by
    rw [← List.append_assoc]
    exact fun _ hm => List.mem_append_left _ (hl hm)
  have h₀ : |(tReflection c N - tReflectedRef c N P) (bits N L)| ≤ kernel (spacedCell c) N H S u L.prod := by
    have hs' : L ⊆ A ++ I ++ K := fun _ hm => List.mem_append_left _ (hl hm)
    rw [tReflected_trace h.nodup hd (List.Subset.trans hs' hs.subset)
      (fun p hm => hp p (hs' hm)) ha',abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
    exact cost h r he ha ht hd hsub hc
  rcases hK with rfl|rfl
  · simpa only [restrictBy_apply,prefixMask,one_mul] using h₀
  by_cases h3 : 3 ∣ N
  · simpa only [restrictBy_apply,prefixMask,extend,hit,ite_eq_left h3,sub_zero,one_mul]
      using h₀
  have h3' : 3 ∉ A ++ I := by
    have hnd := h.nodup.sublist hs
    exact fun hm => (List.nodup_append.mp hnd).2.2 3 hm 3 (by simp) rfl
  have hc3 := head_coprime Nat.prime_three (fun hL => h3' (hl hL))
    (fun p hm => hp p (List.mem_append_left _ (hl hm)))
  have hs' : 3::L ⊆ A ++ I ++ [3] := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hL
    · simp
    exact List.mem_append_left _ (hl hL)
  have hd' := List.nodup_cons.mpr ⟨show 3 ∉ L from fun hm => h3' (hl hm),hd⟩
  have hot : ∀ p ∈ 3::L, ¬p ∣ N := by
    intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact h3
    exact ha' p hm
  rw [three_trace r.z3 h.support h.nodup hd' (List.Subset.trans hs' hs.subset)
    (fun p hm => hp p (hs' hm)) hot,abs_div,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  have hk := cost h r he ha ht hd' (by rw [← List.append_assoc]; exact hs')
    (R:=other N L.prod) (by rw [List.prod_cons]; exact other_coprime h3 hc3 hc)
  rw [List.prod_cons] at hk
  exact hk.trans ((kernel_cost (spacedCell c) N S (c.bpos.le.trans r.height)
    (show 0 ≤ u by linarith only [ht,log_natCast_nonneg A.prod,
      log_natCast_nonneg (I ++ [3]).prod])).down 3 _ le_rfl)
end
section
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {C M key t w : ℝ}
    {F : ℕ → ℝ} (h : MidInput c N P C M)
include h
set_option maxHeartbeats 5000000 in
theorem amplitude {K : List ℕ} (hL : 42 ≤ log N)
    (hb : ProductBound N (restrictBy (tReflection c N - tReflectedRef c N P) (prefixMask N K)) (A ++ I) F)
    (hf : ModulusCost F) (he : P ++ seven = J ++ (I ++ K)) (ha : A.Sublist J) :
    |value (tReflectedSample c N P key C) (M / 0.2814) (I ++ K) A| ≤
      1.00001 * 2 ^ I.length / v (I ++ K) * (A.prod * F A.prod / M) := by
  let D := tReflectedSample c N P key C
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one h.scale
  have hM : 0 < M := by linarith only [h.lower]
  have ht : (A ++ I ++ K).Sublist (P ++ seven) := by rw [he,List.append_assoc]; exact ha.append (List.Sublist.refl _)
  have hs := (List.sublist_append_left (A++I) K).trans ht
  have hi : (I ++ K).Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hA : A.Sublist (P ++ seven) := (List.sublist_append_left _ _).trans hs
  have hp := fun p hm => h.primes p (hA.subset hm)
  have ho := fun p hm => (h.primes p (hi.subset hm)).2
  have hv : 0 < v (I ++ K) := (prob_range (N:=N) (h.nodup.sublist hi) ho).2.2
  have hu := hb.packet_bound (A:=A) (I:=I) (J:=[]) hf D h.large (fun p hm => ho p (List.mem_append_left _ hm))
    (fun p hm => (hp p hm).2) (by simpa using h.nodup.sublist hs) (by simp) 1
  rw [restrictBy_apply] at hu
  simp only [bits,List.map_nil,List.prod_nil,mul_one] at hu
  have hx : D.lam 1 ≤ 0.0000025 := by
    have hL' : 42 ≤ D.L := hL
    have hh : 0 < D.L := by linarith
    unfold Sample.lam
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hL']
  have hF := hf.pos A.prod
  have hz := factor_le D (show 0 < C*0.2814 by positivity) (fun p hm => (hp p hm).1)
  have hfac : D.factor A ≤ (A.prod:ℝ) / 0.2814 := by
    have hle : D.factor A ≤ ((1*A.prod:ℕ):ℝ)/(C*0.2814) := hz.2
    rw [one_mul] at hle
    exact hle.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by linarith only [h.scale]))
  change |value D _ _ _| ≤ _
  rw [value,E,SignedStep.measure,abs_div,abs_mul,abs_of_pos (show 0 < v (I ++ K) * (M/0.2814)
    by positivity),abs_of_nonneg hz.1]
  simp_rw [mask_split I K]
  have hu' : |(tReflection c N - tReflectedRef c N P) (fun ω => (prefixMask N I ω * prefixMask N K ω) * packet (hit N) g D.lam 1 A ω)| ≤ (1 + 4 * D.lam 1) * (2^I.length * F A.prod) := by
    refine le_trans (le_of_eq ?_) hu
    congr 2
    funext ω
    ring
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul hfac hu' (abs_nonneg _) (by positivity))
    (by positivity))
  have hh := mul_le_mul_of_nonneg_right (show 1+4*D.lam 1 ≤ 1.00001 by linarith only [hx])
    (show 0 ≤ 2 ^ I.length * F A.prod by positivity)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
    (by positivity))
  exact le_of_eq (by ring)
set_option maxHeartbeats 5000000 in
theorem bound {ξ H S G m u : ℝ} (r : Plan c N P ξ t H S G m M)
    (he : P ++ seven = J ++ I) (ha : A.Sublist J) {k : ℕ}
    (hk : Fits (tReflectedSample c N P key C) t w A k)
    (hl : log I.prod + (H-u)/2 ≤ k*w) :
    |value (tReflectedSample c N P key C) (M / 0.2814) I A| ≤
      2^(rest I).length / v I * debit H S G m u (k*w) := by
  have hA : A.Sublist (P ++ seven) := by rw [he]; exact ha.trans (List.sublist_append_left _ _)
  have hprime := fun p hm => (h.primes p (hA.subset hm)).1
  have hpos := list_primes_pos hprime
  rw [Fits,logProduct_eq _ Nat.one_pos hprime] at hk
  change k*w ≤ t - log ((1*A.prod:ℕ):ℝ) at hk
  rw [one_mul] at hk
  have ht : log A.prod + log I.prod ≤ u/2 := by
    linarith only [hl,hk,r.time,r.within,r.height]
  have hH := c.bpos.le.trans r.height
  have hu : 0 ≤ u := by linarith only [ht, log_natCast_nonneg A.prod,log_natCast_nonneg I.prod]
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hs : ∃ K, (K = [] ∨ K = [3]) ∧ I = rest I ++ K := by
    unfold rest
    split
    · exact ⟨[3],Or.inr rfl,by assumption⟩
    · exact ⟨[],Or.inl rfl,by simp⟩
  obtain ⟨K,hK,he'⟩ := hs
  have hb := amplitude h (key:=key) r.length (product_cost h r (he.trans (congrArg (J ++ ·) he'))
    ha (u:=u) (by rw [← he']; exact ht) hK) (kernel_cost (spacedCell c) N S hH hu)
    (he.trans (congrArg (J ++ ·) he')) ha
  rw [← he'] at hb
  apply hb.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (kernel_payment (S:=S) h.positive hpos hH hu r.time r.positive r.lower r.gap hk)
    (by positivity : 0 ≤ 2^(rest I).length / v I))
  exact le_of_eq (by ring)
end
end
end
section
open Lanes OpeningGroup
def poly (u : ℕ) :=
  let x := max 8640 (2170+144*u)
  2*(259*x^2 + 1296*x*288 + 1884*288^2)
def saves : List ℕ := [0,3,6,9,12,15]
variable (z : OpeningGroup) (ref : Bool) (x y : ℕ)
def coeff (s : ℕ) (I : List ℕ) : ℕ × ℕ :=
  let u := z.H-2*s
  if ref then
    let i := if I = I.dropLast ++ [3] then I.dropLast.length else I.length
    let f := 2^i * vDen I * 100001 * 3 * z.H * S * poly u
    let d := vNum I * 100000 * 2 * z.m * 1000000000
    (ceilQuot (f*z.a) d,ceilQuot (f*z.b) d)
  else (ceilQuot (S*6*100001*2^I.length*(25000*u+601*193)) (100000*193000),0)
def readjust (I : List ℕ) (X : Pair) : List ℕ → Pair
  | [] => X
  | s::l =>
    let P := coeff z ref s I
    refresh z.n (z.gate I + s*z.K) P.1 P.2 x y (readjust I X l)
def replay : List ℕ → Pair
  | [] => readjust z ref x y [] (Lanes.start z.n (capInt ref) (z.seed ref)) saves
  | p::I =>
    let Y := z.next ref p (replay I)
    if p ≤ 19 then readjust z ref x y (p::I) Y saves else Y
def first := replay z ref x y opening
def initial := first z ref (fast z.K z.n) (slow z.K z.n)
end
section
open Real Lanes
section
open Middle (rest)
section
open SpectralChen.Intervals.Rows.Quadratic (eta)
def RefPay (H u m a b : ℕ) (I : List ℕ) (A B : ℕ) : Prop :=
  let f := 2^(rest I).length * vDen I * 100001 * 3 * H * S * poly u
  let d := vNum I * 100000 * 2 * m * 1000000000
  f*a ≤ A*d ∧ f*b ≤ B*d
variable {n K k x y r t H u A B m a b j : ℕ} {I : List ℕ} {G σ μ : ℝ}
theorem moment_poly (u : ℕ) : moment u = (poly u:ℝ)/1000000000 := by
  unfold moment poly SpectralChen.Intervals.Rows.Ordered.Moment.price
  push_cast
  ring
def prefactor (H u μ : ℝ) (I : List ℕ) :=
  2^(rest I).length / v I * (1.00001 * (1.5 * H / μ * moment u))
set_option maxHeartbeats 5000000 in
theorem product_factor (ho : ∀ p ∈ I, 3 ≤ p) (hm : 0 < m)
    (hμ : m/(S:ℝ) ≤ μ)
    (h : 2^(rest I).length * vDen I * 100001 * 3 * H * S * poly u * a ≤
      A * (vNum I * 100000 * 2 * m * 1000000000)) :
    prefactor H u μ I * (a/(S:ℝ)) ≤ A/(S:ℝ) := by
  have h' : (2:ℝ)^(rest I).length * vDen I * 100001 * 3 * H * S * poly u * a ≤
      (A:ℝ) * (vNum I * 100000 * 2 * m * 1000000000) := by exact_mod_cast h
  obtain ⟨hn,hd,hv⟩ := ratio ho
  have hs := scale_pos
  have hμ' : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  unfold prefactor
  rw [moment_poly,hv]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hμ)
      (by positivity)) (by positivity)) (by positivity)) (by positivity))
  field_simp
  linarith only [h']
def productPrice (w H u σ G μ : ℝ) : Price := fun I k =>
  2^(rest I).length / v I * debit H σ G μ u (k*w)
set_option maxHeartbeats 5000000 in
theorem major_product {g₀ d : ℕ} (K H u : ℕ) (hm : 0 < m)
    (hμ : m/(S:ℝ) ≤ μ) (hσ : σ * (S:ℝ)^2 ≤ (a:ℝ)^2)
    (hd : 0 < d) (hg : g₀/(d:ℝ) ≤ G)
    (hb : 2*(S*prec)^2 ≤ (b*lower g₀ (2*d))^2) :
    Major K (productPrice (1/K) H u σ G μ) (RefPay H u m a b) := by
  intro I A B ho hp k
  have hs := scale_pos
  have hμ' : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  obtain ⟨hn,hd',hv⟩ := ratio ho
  have hnn : 0 ≤ prefactor H u μ I := by
    have hM := moment_nonneg (show 0 ≤ (u:ℝ) by positivity)
    unfold prefactor
    rw [hv]
    positivity
  have hx : √σ ≤ a/(S:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    rw [div_pow]
    exact ⟨by positivity,(le_div_iff₀ (by positivity)).mpr hσ⟩
  have hA := (mul_le_mul_of_nonneg_left hx hnn).trans (product_factor ho hm hμ hp.1)
  have hB := (mul_le_mul_of_nonneg_left (Finite.gap_factor hd hg hb) hnn).trans
    (product_factor ho hm hμ hp.2)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right hA (exp_pos _).le)
    (mul_le_mul_of_nonneg_right hB (exp_pos _).le))
  unfold productPrice debit prefactor
  rw [show -(G+ k*(1/(K:ℝ)))/2 = -G/2 + -(k*(1/(K:ℝ)))/2 by ring,exp_add]
  exact le_of_eq (by ring)
end
section
variable (z : OpeningGroup) {fast slow : ℕ}
variable (ref : Bool) (x y : ℕ)
def pay (s : ℕ) : Rule :=
  if ref then RefPay z.H (z.H-2*s) z.m z.a z.b else PrimePay (z.H-2*s)
def checkPay (s : ℕ) (I : List ℕ) (A B : ℕ) : Bool :=
  let u := z.H-2*s
  if ref then
    let i := if I = I.dropLast ++ [3] then I.dropLast.length else I.length
    let f := 2^i * vDen I * 100001 * 3 * z.H * S * poly u
    let d := vNum I * 100000 * 2 * z.m * 1000000000
    decide (f*z.a ≤ A*d ∧ f*z.b ≤ B*d)
  else decide (S*6*100001*2^I.length*(25000*u+601*193) ≤ A*(100000*193000))
def checkPrice (I : List ℕ) (s : ℕ) :=
  let P := coeff z ref s I
  decide (P.1 < 2^98 ∧ P.2 < 2^98 ∧ I.prod*prec ≤ lower (z.gate I) z.K) &&
    checkPay z ref s I P.1 P.2
def check : List ℕ → Bool
  | [] => saves.all (checkPrice z ref [])
  | p::I =>
    check I && (replay z ref x y I).check z.n && z.checkRate p &&
      (if p ≤ 19 then saves.all (checkPrice z ref (p::I)) else true)
def verified :=
  check z ref (Lanes.fast z.K z.n) (Lanes.slow z.K z.n) opening &&
    (initial z ref).check z.n && antiCheck z.n (initial z ref)
theorem pay_ok {I : List ℕ} {A B s : ℕ} (h : checkPay z ref s I A B = true) :
    pay z ref s I A B := by
  cases ref <;> simpa [checkPay,pay,PrimePay,RefPay,rest,apply_ite List.length] using h
theorem price_ok {I : List ℕ} {s : ℕ} (h : checkPrice z ref I s = true) :
    QuoteOk z.K (pay z ref s) I (z.gate I) (coeff z ref s I).1 (coeff z ref s I).2 := by
  simp only [checkPrice,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2.1,pay_ok z ref h.2,h.1.2.2⟩
theorem antitone {z : OpeningGroup} {ref : Bool} {cap : ℝ}
    (h : verified z ref = true) (hc : 0 ≤ cap) :
    Antitone (view z.n cap (initial z ref)) :=
  anti_spec hc (Bool.and_eq_true _ _ |>.mp h).2
end
end
section
open OpeningGroup (capInt rate cap_le)
variable {z : OpeningGroup} {ref : Bool} {x y : ℕ}
    {D : Sample} {a t cap seed : ℝ} {L J I : List ℕ} {X : Pair} {prices : ℕ → Price}
structure Ready (z : OpeningGroup) (ref : Bool) (x y : ℕ) (D : Sample)
    (a t cap seed : ℝ) (L : List ℕ) (prices : ℕ → Price) : Prop where
  valid : z.valid = true
  tables : Tables z.K z.n x y
  coeff : 0 < a
  time : t ≤ z.H/2
  odd : ∀ p ∈ L, 3 ≤ p
  bound : Cap D a cap L
  pos : 0 ≤ cap
  top : cap ≤ val (capInt ref)
  seed_le : seed ≤ val (z.seed ref)
  start : Covers D a t (1/z.K) L [] (fun _ => (seed,cap))
  major : ∀ u, Major z.K (prices u) (pay z ref u)
  charge : ∀ {J I A k}, L = J ++ I → A.Sublist J → Finite.Fits D t (1/z.K) A k →
    ∀ u : ℕ, log I.prod + u ≤ k*(1/(z.K:ℝ)) → |value D a I A| ≤ prices u I k
namespace Ready
variable (h : Ready z ref x y D a t cap seed L prices)
include h
set_option maxHeartbeats 5000000 in
theorem update (he : L = J ++ I) (hx : X.wide z.n)
    (hc : Covers D a t (1/z.K) J I (view z.n cap X))
    (l : List ℕ) (hp : l.all (checkPrice z ref I) = true) :
    (readjust z ref x y I X l).wide z.n ∧
    Covers D a t (1/z.K) J I (view z.n cap (readjust z ref x y I X l)) := by
  induction l with
  | nil => exact ⟨hx,hc⟩
  | cons u l ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    obtain ⟨hw,hs⟩ := ih hp.2
    let X' := readjust z ref x y I X l
    let A := (Central3.coeff z ref u I).1
    let B := (Central3.coeff z ref u I).2
    let j := z.gate I + u*z.K
    have hu := price_ok z ref hp.1
    have hh {k : ℕ} (hk : k < z.n) :=
      lane_head hk hw (quote_small z.n A B x y) j
    rw [readjust]
    change (refresh z.n j A B x y X').wide z.n ∧
      Covers D a t (1/z.K) J I (view z.n cap (refresh z.n j A B x y X'))
    constructor
    · constructor
      · intro k hk
        rw [refresh,(hh hk).1]
        split
        · exact lt_of_le_of_lt (min_le_left _ _) (hw.1 k hk)
        · exact hw.1 k hk
      · intro k hk
        rw [refresh,(hh hk).2]
        split
        · exact lt_of_le_of_lt (min_le_left _ _) (hw.2 k hk)
        · exact hw.2 k hk
    intro T ha hact k hk
    have ho : ∀ p ∈ I, 3 ≤ p := fun p hm => h.odd p (by rw [he]; exact List.mem_append_right _ hm)
    have hp' : 0 < I.prod := by
      clear * - ho
      induction I with
      | nil => simp
      | cons p I ih =>
        have := ho p List.mem_cons_self
        rw [List.prod_cons]
        exact Nat.mul_pos (by omega) (ih fun p hm => ho p (List.mem_cons_of_mem _ hm))
    have hn : 0 ≤ D.logProduct T := by
      unfold Sample.logProduct
      apply add_nonneg (log_natCast_nonneg _)
      clear * - T
      induction T with
      | nil => simp
      | cons p T ih => simpa using add_nonneg (log_natCast_nonneg p) ih
    have hi := z.covers_range h.valid h.tables k
      (hk.trans ((sub_le_self _ hn).trans h.time))
    have hv := hs T ha hact k hk
    rw [view_at _ _ hi] at hv
    rw [refresh,view_at _ _ hi,(hh hi).1,(hh hi).2]
    by_cases hj : j ≤ k
    · have hk' : log I.prod + u ≤ k*(1/(z.K:ℝ)) := by
        have hpos := h.tables.pos
        apply le_trans (add_le_add_left (log_bound hp' hpos hu.shift) _)
        rw [← div_eq_mul_one_div]
        have hj' : (z.gate I:ℝ) + u*z.K ≤ k := by exact_mod_cast hj
        field_simp
        linarith only [hj']
      have hb := (h.charge he ha hk u hk').trans
        ((h.major u).quote_bound h.tables ho hu.charge hu.sizeA hu.sizeB hi)
      rw [ite_eq_left hj,ite_eq_left hj,val_min,val_min]
      exact ⟨le_min hv.1 ((le_abs_self _).trans hb),le_min (hv.2.trans (min_le_left _ _))
        (le_min (hv.2.trans (min_le_right _ _)) ((neg_le_abs _).trans hb))⟩
    · rw [ite_eq_right hj,ite_eq_right hj]
      exact hv
set_option maxHeartbeats 5000000 in
theorem replay_ok (he : L = J ++ I) (hc : check z ref x y I = true) :
    Covers D a t (1/z.K) J I (view z.n cap (replay z ref x y I)) := by
  have hc' : capInt ref < lim := by cases ref <;> decide
  induction I generalizing J with
  | nil =>
    have hb : z.seed ref < lim := by
      obtain ⟨_,_,_,_,_,h₁,h₂⟩ := z.valid_spec h.valid
      cases ref
      · exact h₂
      · exact h₁
    have hx : (Lanes.start z.n (capInt ref) (z.seed ref)).bounded z.n :=
      ⟨fits_fill _ hb,fits_fill _ hc'⟩
    rw [List.append_nil] at he
    subst J
    exact (h.update (by simp) hx.wide
      (h.start.guards h.time (guards_start hc' hb h.top h.seed_le
        (z.covers_range h.valid h.tables))) saves hc).2
  | cons p I ih =>
    simp only [check,Bool.and_eq_true] at hc
    have hprev := ih (J:=J++[p]) (by simp [he]) hc.1.1.1
    have hr := z.rate_ok hc.1.2
    have hx := Pair.check_spec hc.1.1.2
    have hv := view_valid z.n h.pos (replay z ref x y I)
    obtain ⟨ha,hj⟩ := hr.bounds h.tables.pos
    have h₁ := hprev.advance h.coeff he h.odd h.bound hv hj
    have h₂ := (h₁.mono (SignedStep.mass_mono hv ha)).guards h.time
      (view_step hx hc' hr.upper h.top (z.covers_range h.valid h.tables) (z.shift p))
    rw [replay]
    split
    · rename_i hp
      rw [ite_eq_left hp] at hc
      exact (h.update he (step_wide hx hx.wide hc' hr.upper _) h₂ saves hc.2).2
    · exact h₂
end Ready
end
end
section
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.Clock (P)
open SignedReflection.Targets
open Real
def accept (z : OpeningGroup) (ref : Bool) (m r : ℕ) :=
  validStream z.n (OpeningGroup.capInt ref) m z.K (initial z ref) (lengthTo z.K r)
def terminal (z : OpeningGroup) (ref : Bool) (m r : ℕ) :=
  finish z.n (OpeningGroup.capInt ref) m z.K (initial z ref) r
def result (z : OpeningGroup) (ref : Bool) (m r : ℕ) :=
  view z.n (limit ref) (terminal z ref m r)
variable {z : OpeningGroup} {ref : Bool} {r R m : ℕ} {Z t s : ℝ} {D : Sample}
theorem initial_bound (htab : checkTables z.K z.n = true) (hZ : 4.875 ≤ Z)
    (he : Z = (r:ℝ)/z.K) : firstBin z.K ≤ r := by
  have h := (tables_spec htab).pos
  have hk : (0:ℝ) < z.K := by positivity
  have hz : (153:ℝ)/32 ≤ (r:ℝ)/z.K := by linarith
  rw [div_le_div_iff₀ (by norm_num) hk] at hz
  have hh : z.K*153 ≤ r*32 := by rw [Nat.mul_comm z.K]; exact_mod_cast hz
  unfold firstBin
  exact (Nat.div_le_div_right (c:=32) hh).trans (by rw [Nat.mul_div_cancel _ (by decide : 0<32)])
set_option maxHeartbeats 5000000 in
theorem transfer (G : GRH) (hvalid : z.valid = true) (htab : checkTables z.K z.n = true)
    (hi : verified z ref = true)
    (hh : z.K ∣ 32) (hZ : 4.875 ≤ Z) (he : Z = (r:ℝ)/z.K)
    (ht : t ≤ z.H/2) (hv : accept z ref m R = true) (hle : r ≤ R)
    (hp : pays (extra z.K r) = true) (hs : 0 < s)
    (h0 : Covers D s t (1/z.K) (outerList Z) opening (view z.n (limit ref) (initial z ref)))
    (hc : Cap D s (limit ref) (P Z ++ seven)) :
    Covers D s t (1/z.K) [] (P Z ++ seven) (result z ref m r) := by
  have hT := tables_spec htab
  have hK := hT.pos
  have hR := initial_bound htab hZ he
  have hmax := z.covers_range hvalid hT
  have hce : OpeningGroup.capInt ref < lim := by cases ref <;> decide
  have hL := limit_nonneg ref
  have hl : lengthTo z.K r ≤ lengthTo z.K R := by unfold lengthTo; omega
  have hguard := finish_guard hce hL (OpeningGroup.cap_le ref) hmax hR hv hl hp
  have hodd : ∀ p ∈ P Z ++ seven, 3 ≤ p := fun _ h =>
    ((Intervals.Rows.Ordered.Grid.mem_P_base hZ).mp h).2.1
  have h' := Covers.guarded (J:=[]) (B:=outerList Z) h0 hs (Lanes.split_base hZ)
    hodd hc (view_valid _ hL _) (Central3.antitone hi hL)
    (fun p _ => shift_time hK p) (shift_sorted_base hZ _) hguard
    (transport_mass_base G hh hK hZ he hR) (by positivity) ht
  rw [← Lanes.split_base hZ] at h'
  exact h'
end
end Resolvent.Finite.Central3
namespace Intervals.Rows.Ordered.Shift
open Real SmoothingLimit
set_option maxHeartbeats 5000000 in
theorem tent33_bound {r w : ℝ} (hr : 0 ≤ r) (h₀ : w ≤ 0.554)
    (h₁ : r*w ≤ 0.0607) (h₂ : r^2*w ≤ 7.77) :
    w ≤ 0.398*(0.7/(0.7^2+r^2)) + 0.178*(50/(50^2+r^2)) := by
  rw [← mul_div_assoc,← mul_div_assoc (0.178:ℝ)]
  have hs : 0 < 0.7^2+r^2 := by positivity
  have hl : 0 < 50^2+r^2 := by positivity
  by_cases h : r ≤ 4.4
  · refine le_add_of_le_of_nonneg ((le_div_iff₀ hs).mpr ?_) (by positivity)
    rcases le_total r 0.11 with he|he
    · nlinarith only [mul_le_mul_of_nonneg_right h₀ hs.le,pow_le_pow_left₀ hr he 2]
    apply le_of_mul_le_mul_left _ (by linarith : 0 < r)
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hs.le,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he),he]
  have h₃ : 0.271 ≤ r^2*(0.398*0.7/(0.7^2+r^2)) := by
    rw [← mul_div_assoc,le_div_iff₀ hs]
    nlinarith
  have hr0 : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
  rw [mul_add]
  rcases le_total r 128 with he|he
  · refine (show r^2*w ≤ 0.0607*r by nlinarith only [mul_le_mul_of_nonneg_right h₁ hr]).trans
      ((show 0.0607*r ≤ 0.271 + r^2*(0.178*50/(50^2+r^2)) from ?_).trans
        (add_le_add_left h₃ _))
    rw [← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ hl]
    nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg (r-9.1)),
      sq_nonneg (r-9),sq_nonneg r, hr]
  refine h₂.trans ((show (7.77:ℝ) ≤ 0.271+7.50 by norm_num).trans
    (add_le_add h₃ ?_))
  rw [← mul_div_assoc,le_div_iff₀ hl]
  nlinarith
set_option maxHeartbeats 5000000 in
theorem tent33_domination {u A B v : ℝ} (hu : 33 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.74*u) (τ : ℝ)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      0.398*K 0.7 τ ρ + 0.178*K 50 τ ρ := by
  have hu0 : 0 < u := by linarith
  obtain ⟨h₀,h₁,h₂⟩ := smoothlimit_window_envelopes (τ:=τ) hu0
    (by linarith : u < A) hAB (by linarith : B < v) hρ
  rw [hA,hB] at h₂
  have ha : log (v/u) ≤ 0.554 := by
    have hv0 : 0 < v := by linarith
    refine (log_le_log (by positivity) ((div_le_iff₀ hu0).mpr hv)).trans ?_
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.74^5/2^4)
    rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have hb : 2/u ≤ 0.0607 := (div_le_iff₀ hu0).mpr (by linarith)
  have hc : (2/(1/64)+2/(1/64))/u+5/u^2 ≤ 7.77 := by
    field_simp
    nlinarith
  simpa only [K,sq_abs] using tent33_bound (abs_nonneg _) (h₀.trans ha) (h₁.trans hb) (h₂.trans hc)
variable {q : ℕ} {s : ℝ}
set_option maxHeartbeats 5000000 in
theorem euler_atleast_50 (χ : DirichletCharacter ℂ q) (t : ℝ) (hs : 50 ≤ s) :
    ‖euler χ s t‖ ≤ 0.03 := by
  have he (n : ℕ) : ‖term χ s t n‖ ≤ 0.03 * ‖term χ 2 t n‖ := by
    rcases n with _ | _ | n
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    · simp [term,weighted,SmoothingLimit.smoothlimit_gm_coefficient]
    let x := (↑(n+2:ℕ):ℝ)
    have h := log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ x by unfold x; push_cast; linarith)
    have h' : exp (-((s-2))*log x) ≤ 0.03 := by
      rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      nlinarith [add_one_le_exp ((s-2)*log x),log_two_gt_d9]
    rw [term,term,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
      (exp_pos _).le,Real.norm_of_nonneg (exp_pos _).le]
    change ‖_‖ * exp (-s*log x) ≤ 0.03 * (‖_‖ * exp (-2*log x))
    rw [show -s*log x = -(s-2)*log x + -2*log x by ring,exp_add,mul_left_comm (0.03:ℝ)]
    gcongr
  have h := term_sum χ (by linarith : (1:ℝ)<s) t
  refine (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum he ((term_sum χ
    (by norm_num : (1:ℝ)<2) t).mul_left _)).trans ?_)
  rw [tsum_mul_left]
  linarith [sum_two χ t]
variable [NeZero q] {χ : DirichletCharacter ℂ q}
set_option maxHeartbeats 5000000 in
theorem mass_at_50 (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (t : ℝ) :
    mass χ 50 t ≤ 0.5*log ((q:ℝ)*(4+|t|)) + 0.51 := by
  have h₂ := mass_bound hq hp grh (by norm_num : (2:ℝ) ≤ 50.5) t
  rw [show (50.5:ℝ)-1/2 = 50 by norm_num] at h₂
  have he := log_le_log (by positivity : (0:ℝ)<50.5+2+|t|)
    (show 50.5+2+|t| ≤ (2:ℝ)^4*(4+|t|) by linarith [abs_nonneg t])
  rw [log_mul (by positivity) (by positivity),log_pow] at he
  push_cast at he
  have hq0 : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [log_mul hq0.ne' (by positivity)]
  linarith only [h₂,he,log_pi,log_two_lt_d9,euler_atleast_50 χ t (by norm_num : (50:ℝ)≤50.5)]
theorem tent33_mass_pair (hq : q ≠ 1) (hp : χ.IsPrimitive) (grh : smoothlimit_grh) (τ : ℝ) :
    0.398*mass χ 0.7 τ + 0.178*mass χ 50 τ ≤
      0.288*log ((q:ℝ)*(4+|τ|)) + 1.60 := by
  linarith only [mass_fifth hq hp grh τ,mass_at_50 hq hp grh τ]
end Intervals.Rows.Ordered.Shift
end SpectralChen
namespace SignedReflection.Reciprocal.Tent33
open Real Finset SpectralChen.Intervals.Rows.Ordered
open scoped ArithmeticFunction
variable {u v : ℝ} {p : ℕ}
private lemma exp_saving (hu : 33 ≤ u) : exp (-u/6) ≤ 0.005 := by
  have hh : 215 ≤ exp (u/6) := calc
    _ ≤ (2.7:ℝ)^5 * (1+0.5+0.5^2/2) := by norm_num
    _ ≤ (exp 1)^5 * exp 0.5 := by
      gcongr
      · linarith only [exp_one_gt_d9]
      · have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5) 3
        norm_num [sum_range_succ] at h
        linarith only [h]
    _ = exp (↑(5:ℕ)*1+0.5) := by rw [exp_add,exp_nat_mul]
    _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith only [hu])
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [hh]
private lemma geometric_factor (hp : p.Prime) : exp (-log p/3) ≤ 0.8 := by
  have h : 0.23 ≤ log p/3 := by
    have ht := log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hp.two_le : (2:ℝ) ≤ p)
    linarith only [ht,log_two_gt_d9]
  have hh := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.23) 3).trans (exp_le_exp.mpr h)
  norm_num [sum_range_succ] at hh
  rw [neg_div,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [hh]
def highPower (p k : ℕ) : ℝ := 0.005 * (log p / p) * 0.8^k
private lemma high_pos (p k : ℕ) : 0 ≤ highPower p k := by
  have := log_natCast_nonneg p
  unfold highPower
  positivity
set_option maxHeartbeats 5000000 in
private lemma power_saving (hu : 33 ≤ u) (hp : p.Prime) (k : ℕ)
    (h : u < log (↑(p^(k+3):ℕ):ℝ)) :
    Powers.error (p^(k+3)) ≤ highPower p k := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hp₀ := hp.pos
  have hn : 0 < (↑(p^(k+3):ℕ):ℝ) := by positivity
  have ho : 1/√(↑(p^(k+3):ℕ):ℝ) ≤ exp (-u/6) * (1/(p:ℝ)) * exp (-log p/3)^k := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_div one_ne_zero (by positivity),log_one,log_sqrt hn.le,log_mul (by positivity)
      (by positivity),log_pow,log_mul (by positivity) (by positivity),log_exp,log_exp,
      log_div one_ne_zero hp'.ne', log_one,Nat.cast_pow,log_pow]
    rw [Nat.cast_pow,log_pow] at h
    push_cast at h ⊢
    linarith only [h]
  unfold Powers.error
  split
  · exact high_pos _ _
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),ArithmeticFunction.vonMangoldt_apply_prime hp]
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_right (exp_saving hu)
    (by positivity : 0 ≤ 1/(p:ℝ))) (pow_le_pow_left₀ (exp_pos _).le (geometric_factor hp) k)
      (by positivity) (by positivity)
  unfold highPower
  have h₂ := mul_le_mul_of_nonneg_left (ho.trans h₁) (log_natCast_nonneg p)
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₂]
private lemma sum_delta {m : ℕ} (s : Finset ℕ) (f : ℕ → ℝ) (idx : ℕ → ℕ)
    (hf : ∀ k, 0 ≤ f k) :
    (∑ n ∈ range (m+1), ∑ k ∈ s, if n = idx k then f k else 0) ≤ ∑ k ∈ s, f k := by
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact hf k
set_option maxHeartbeats 5000000 in
lemma power_cost_fine (hu : 33 ≤ u) (hv : u ≤ v) :
    (∑ n ∈ range (⌊exp v⌋₊+1), if u < log n then Powers.error n else 0) ≤
      (v-u)/2 + 1.9 + 0.017*v := by
  let m := ⌊exp v⌋₊
  let M := ⌊exp (v/3)⌋₊
  let I := Ioc ⌊exp (u/2)⌋₊ ⌊exp (v/2)⌋₊
  let sq := fun n : ℕ => ∑ d ∈ I, if n = d^2 then Λ d / d else 0
  let big := fun n : ℕ => ∑ p ∈ Powers.bases M,
    ∑ k ∈ range m, if n = p^(k+3) then highPower p k else 0
  have hsq (d : ℕ) : 0 ≤ Λ d / d :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hs₀ (n : ℕ) : 0 ≤ sq n := sum_nonneg fun d _ => ite_nonneg (hsq d) le_rfl
  have hb₀ (n : ℕ) : 0 ≤ big n :=
    sum_nonneg fun p _ => sum_nonneg fun k _ => ite_nonneg (high_pos p k) le_rfl
  have point (n : ℕ) (hn : n ∈ range (m+1)) :
      (if u < log n then Powers.error n else 0) ≤ sq n + big n := by
    have hpos := add_nonneg (hs₀ n) (hb₀ n)
    split
    case isFalse => exact hpos
    rename_i hlog
    by_cases h : Powers.error n = 0
    · rwa [h]
    have hnp : ¬ n.Prime := fun hp => h (ite_eq_left hp)
    have hvn : Λ n ≠ 0 := fun he => h (by simp [Powers.error,he])
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvn)
    have hk₂ : 2 ≤ k := by
      by_contra! hlt
      have he : k = 1 := by omega
      exact hnp (by simpa [he] using hp)
    have hn' : p^k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hp₀ := hp.pos
    have hupper := (log_le_iff_le_exp (by positivity : 0 < (↑(p^k:ℕ):ℝ))).mpr
      ((Nat.cast_le.mpr hn').trans (Nat.floor_le (exp_pos v).le))
    rw [Nat.cast_pow,log_pow] at hupper
    by_cases e : k = 2
    · subst k
      rw [Nat.cast_pow,log_pow] at hlog
      push_cast at hlog hupper
      have hpi : p ∈ I := mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr
        ((lt_log_iff_exp_lt hp').mp (by linarith only [hlog])),
        Nat.le_floor ((log_le_iff_le_exp hp').mp (by linarith only [hupper]))⟩
      apply le_add_of_le_of_nonneg _ (hb₀ _)
      refine le_trans ?_ (single_le_sum (f := fun d => if p^2 = d^2 then Λ d / d else 0)
        (fun d _ => ite_nonneg (hsq d) le_rfl) hpi)
      rw [Powers.error,ite_eq_right hnp,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
        Nat.cast_pow,sqrt_sq hp'.le,ite_eq_left rfl]
    have hk₃ : 3 ≤ k := by omega
    have hpm : p ∈ Powers.bases M := by
      have he : (3:ℝ) ≤ k := by exact_mod_cast hk₃
      have hl : log p ≤ v/3 := by
        linarith only [hupper,mul_le_mul_of_nonneg_right he (log_natCast_nonneg p)]
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor
        ((log_le_iff_le_exp hp').mp hl)⟩,hp⟩
    have hkm : k-3 ∈ range m := mem_range.mpr (by have := Nat.lt_pow_self (n:=k) hp.one_lt; omega)
    apply le_add_of_nonneg_of_le (hs₀ _) _
    let term (q j : ℕ) := if p^k = q^(j+3) then highPower q j else 0
    have ht (q j : ℕ) : 0 ≤ term q j := ite_nonneg (high_pos q j) le_rfl
    refine le_trans ?_ (single_le_sum (f := fun q => ∑ j ∈ range m, term q j)
      (fun q _ => sum_nonneg fun j _ => ht q j) hpm)
    refine le_trans ?_ (single_le_sum (f := term p) (fun j _ => ht p j) hkm)
    have h := power_saving hu hp (k-3) (by rwa [Nat.sub_add_cancel hk₃])
    rw [Nat.sub_add_cancel hk₃] at h
    simpa only [term,Nat.sub_add_cancel hk₃,ite_true] using h
  have h₁ : (∑ n ∈ range (m+1), sq n) ≤ v/2-u/2+1.9 :=
    (sum_delta I (fun d => Λ d/d) (fun d => d^2) hsq).trans
      (Middle.square_sum (by linarith) (by linarith) (by linarith))
  have h₂ : (∑ n ∈ range (m+1), big n) ≤ 0.017*v := by
    unfold big
    rw [sum_comm]
    have hj (p : ℕ) (_ : p ∈ Powers.bases M) :
        (∑ n ∈ range (m+1), ∑ k ∈ range m, if n = p^(k+3) then highPower p k else 0)
          ≤ 0.025*(log p/p) := by
      apply le_trans (sum_delta _ (highPower p) (fun k => p^(k+3)) (high_pos p))
      unfold highPower
      rw [← mul_sum,geom_sum_eq (by norm_num : (0.8:ℝ) ≠ 1)]
      have h : ((0.8:ℝ)^m-1)/(0.8-1) ≤ 5 := by
        rw [div_le_iff_of_neg (by norm_num : (0.8:ℝ)-1 < 0)]
        linarith only [show 0 ≤ (0.8:ℝ)^m by positivity]
      linarith only [mul_le_mul_of_nonneg_left h (div_nonneg (log_natCast_nonneg p)
        (Nat.cast_nonneg p))]
    have hM : 0 < M := Nat.floor_pos.mpr (one_le_exp_iff.mpr (by linarith))
    have hlog : log M ≤ v/3 := (log_le_iff_le_exp (by exact_mod_cast hM)).mpr
      (Nat.floor_le (exp_pos _).le)
    apply le_trans (sum_le_sum hj)
    rw [← mul_sum]
    linarith only [Powers.avg M hM,hlog,hu,hv]
  apply le_trans (sum_le_sum point)
  rw [sum_add_distrib]
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Tent33
namespace SpectralChen.Intervals.Rows.Ordered
open Finset Real SmoothingLimit SpectralChen.Intervals.Fourier
namespace Shift
set_option maxHeartbeats 5000000 in
theorem tent33_critical {u A B v : ℝ} (hu : 33 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.74*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ
      (smoothlimit_laplace (smoothlimit_window u A B v τ)) ρ‖ ≤
      0.288*log ((q:ℝ)*(4+|τ|)) + 1.60 := by
  classical
  let W := smoothlimit_laplace (smoothlimit_window u A B v τ)
  have h₁ := (density_sum hp (by norm_num : (0:ℝ)<0.7) τ).mul_left 0.398
  have h₂ := (density_sum hp (by norm_num : (0:ℝ)<50) τ).mul_left 0.178
  have hm (z : ℂ) : ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      0.398*density χ (0.7) τ z + 0.178*density χ 50 τ z := by
    rw [← smoothlimit_gm_term_eq,norm_mul,density,density,mul_left_comm (0.398:ℝ),
      mul_left_comm (0.178:ℝ),← mul_add]
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact mul_le_mul_of_nonneg_left
        (tent33_domination hu hA hAB hB hv τ (smoothlimit_gm_line grh hp hz)) (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm (h₁.add h₂)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm (h₁.add h₂)).trans ?_)
  rw [h₁.tsum_add h₂,tsum_mul_left,tsum_mul_left]
  exact tent33_mass_pair hq hp grh τ
set_option maxHeartbeats 5000000 in
theorem tent33_window {u A B v : ℝ} (hu : 33 ≤ u) (hA : A-u = 1/64)
    (hAB : A ≤ B) (hB : v-B = 1/64) (hv : v ≤ 1.74*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      0.288*log ((q:ℝ)*(4+|τ|)) + 1.602 := by
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  rw [smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (Middle.trivial_bound (by linarith) huA hAB hBv (by linarith) τ χ)
    (tent33_critical hu hA hAB hB hv τ hq grh hp)).trans_eq (by ring)
end Shift
namespace Cell
variable (c : Cell) {q : ℕ}
set_option maxHeartbeats 5000000 in
theorem tent33_power (hu : 33 ≤ c.lo) (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo)
    (χ : DirichletCharacter ℂ q) (τ : ℝ) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ)
      (smoothlimit_window c.lo c.Y c.U c.hi τ) -
      twist c.long (c.smooth τ) χ‖ ≤ 0.46 := by
  have hl : 0 < c.lo := by linarith
  have hh : c.lo ≤ c.hi := by unfold lo hi; linarith [c.hpos]
  rw [c.weighted_finite h,twist,long,sum_filter,hi,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ =>
    c.weighted_supported hl h χ τ n)).trans ?_)
  rw [← sum_div,div_le_iff₀ hl]
  have he := SignedReflection.Reciprocal.Tent33.power_cost_fine hu hh
  change (∑ n ∈ range (⌊exp c.hi⌋₊+1), if c.lo < log n then Powers.error n else 0) ≤ _
  linarith only [he,hu,hv]
set_option maxHeartbeats 5000000 in
theorem tent33_T5_strong (grh : smoothlimit_grh) (hh : c.h = 1/64) (hu : 33 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo) (d : ℕ) :
    c.T5 d 0.288 2.17 := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have : NeZero f := ⟨(Nat.pos_of_mem_divisors hf).ne'⟩
  have hb := Shift.tent33_window hu (show c.Y-c.lo = 1/64 by unfold lo; linarith) h
    (show c.hi-c.U = 1/64 by unfold hi; linarith) hv τ hf' (χ := χ) grh
    (mem_filter.mp hχ).2
  have he := c.tent33_power hu h hv χ τ
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hb).trans (by linarith))
theorem tent33_T5 (grh : smoothlimit_grh) (hh : c.h = 1/64) (hu : 33 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo) (d : ℕ) :
    c.T5 d 0.288 2.17 :=
  c.tent33_T5_strong grh hh hu h hv d
end Cell
end SpectralChen.Intervals.Rows.Ordered
namespace SignedReflection.Reciprocal.S09.Deep
namespace DeepExtend165
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨165,170,32,2721,1577385769486514,6305039478318696,6758,256,5328730941332315,11802346098⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p288:CPX p:=by
 have h:=prep p256 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p288 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p332:CPX p:=by
 have h:=prep p320 12
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q512:CPX q:=by
 have h:=prep q448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q512 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q608:CPX q:=by
 have h:=prep q576 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q608 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 4 21120 0x180301018030001802ff01002ff
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 485 793 true block0 :=
  restart p288.ok q608.ok (by decide +kernel)
def block1:=openRows 17 21208 0x30031702803150280b1302803120200310028030f020030d028030c018030b018030a0200308018030701803060180305018030401803030180302
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 485 793 true block1 :=
  restart p320.ok q608.ok (by decide +kernel)
def block2:=openRows 1 21744 0x100319
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b2 : RowsOK setup 485 793 true block2 :=
  restart p320.ok q640.ok (by decide +kernel)
def table := (block0 ++ (block1 ++ block2))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 485 793 true table = true :=
  (b0.join (b1.join b2)).entire p332.ok q640.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end DeepExtend165
namespace DeepExtend170
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨170,180,32,2881,1577385769486514,6305039478318696,6963,256,5328730941332315,7908259414⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : SignedReflection.Packets.HalfLine.TFlex.verified setup (height setup) = true := by decide +kernel
def p := prJob setup
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p0:CPX p:=⟨0,p.x,p.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p64:CPX p:=by
 have h:=prep p0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p128:CPX p:=by
 have h:=prep p64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p192:CPX p:=by
 have h:=prep p128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p256:CPX p:=by
 have h:=prep p192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p320:CPX p:=by
 have h:=prep p256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p352:CPX p:=by
 have h:=prep p320 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p360:CPX p:=by
 have h:=prep p352 8
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := job setup true
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q0:CPX q:=⟨0,q.x,q.start (by decide +kernel)⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q64:CPX q:=by
 have h:=prep q0 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q128:CPX q:=by
 have h:=prep q64 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q192:CPX q:=by
 have h:=prep q128 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q256:CPX q:=by
 have h:=prep q192 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q320:CPX q:=by
 have h:=prep q256 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q384:CPX q:=by
 have h:=prep q320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q448:CPX q:=by
 have h:=prep q384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q512:CPX q:=by
 have h:=prep q448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q512 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q608:CPX q:=by
 have h:=prep q576 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q640:CPX q:=by
 have h:=prep q608 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q672:CPX q:=by
 have h:=prep q640 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q690:CPX q:=by
 have h:=prep q672 18
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 1 21760 0x200318
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 513 843 true block0 :=
  restart p320.ok q608.ok (by decide +kernel)
def block1:=openRows 19 21792 0x38033604003340380331030032f030032d030032b028032a030032802803260280b24028032302003210280320020031f028031d018031c018031b018031a0180319
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 513 843 true block1 :=
  restart p320.ok q640.ok (by decide +kernel)
def block2:=openRows 1 22560 0x400339
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b2 : RowsOK setup 513 843 true block2 :=
  restart p320.ok q672.ok (by decide +kernel)
def block3:=openRows 6 22624 0x20034b058034805003440480341048033e048033b
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b3 : RowsOK setup 513 843 true block3 :=
  restart p352.ok q672.ok (by decide +kernel)
def table := ((block0 ++ block1) ++ (block2 ++ block3))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 513 843 true table = true :=
  ((b0.join b1).join (b2.join b3)).entire p360.ok q690.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end DeepExtend170
end SignedReflection.Reciprocal.S09.Deep
end
