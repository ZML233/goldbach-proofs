import Conjectures.Goldbach.ZwsAllSpectral.High102P18

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace ChenTent
namespace Cut12
open ChenTent.Medium (num edge start finish)
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s H P : ℕ} {L : ℝ}
variable {S : Finset ℕ} {w : ℕ → ℝ}
def extraFar (i : ℕ) : ℝ := if 219 ≤ i then 0.000735 else 0
variable {x u : ℝ}
private lemma lower_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : x*b ≤ b-a) :
    x ≤ log (b/a) := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  rw [log_div hb.ne' ha.ne']
  have h' : a/b ≤ 1-x := (div_le_iff₀ hb).mpr (by linarith only [he])
  linarith only [h,h']
set_option maxHeartbeats 5000000 in
lemma exact_room (g : GRH) (hL : 105 ≤ L) (hu : 9.875 ≤ u)
    (hx : x ≤ 0.003) (he : x*u ≤ u-edge L 14)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p)
    (i : ℕ) (hi : 15 ≤ i) : 0 ≤ room L S 14 i - x - extraFar i := by
  have h₀ : 0 < L := by linarith
  have hu' : 0 < u := by linarith
  have hj : 0 < edge L 14 := by unfold edge num; positivity
  have hv : 0 < edge L i := by unfold edge num; positivity
  have hm : Monotone (edge L) := monotone_nat_of_le_succ (fun k => inc k (by linarith))
  by_cases ha : u ≤ edge L i
  · have hp (p : ℕ) (h : p ∈ under L S i) :
        Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp (edge L i) := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      obtain ⟨hpr,hp'⟩ := hs p h₁
      have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      exact ⟨hpr,(le_log_iff_exp_le h₁).mp hp'.le,(log_le_iff_le_exp h₁).mp h₂⟩
    have hb : mass L S i ≤ log (edge L i/u) + 0.002 - extraFar i := by
      unfold extraFar mass
      split_ifs with hf
      · have h17 : 17 ≤ edge L i := by
          apply le_trans _ (hm hf)
          norm_num [edge,num]
          linarith
        have hh := SignedReflection.Reciprocal.S09.t2_grid_far g hu ha h17 (under L S i) hp
        linarith only [hh]
      · rw [sub_zero]
        exact SignedReflection.Reciprocal.S09.t2_grid g hu ha (under L S i) hp
    have hh := lower_log hj hu' he
    rw [log_div hv.ne' hu'.ne'] at hb
    rw [log_div hu'.ne' hj.ne'] at hh
    unfold room
    rw [log_div hv.ne' hj.ne']
    linarith only [hh,hb]
  · have hem : under L S i = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp hh
      exact ha ((hs p hp).2.le.trans hh)
    have hb : 0.003 ≤ log (edge L i / edge L 14) := by
      apply lower_log hj hv
      have h₁ := hm hi
      norm_num [edge,num] at h₁ ⊢
      linarith
    have hf : extraFar i ≤ 0.000735 := by unfold extraFar; split <;> norm_num
    unfold room mass
    rw [hem,sum_empty]
    linarith only [hb,hx,hf]
set_option maxHeartbeats 5000000 in
lemma exact_step (hw : Local L S w H) (hf : fits H P = true) (g : GRH)
    (hL : 105 ≤ L) (hu : 9.875 ≤ u) (hx : x ≤ 0.003) (he : x*u ≤ u-edge L 14)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p) (he' : edge L 14 ≤ u)
    (k : ℕ) (ha : 14 ≤ k) (hk : k ≤ 733) :
    target w L S k + rate H k * (room L S 14 k - x - extraFar k)
      + rate H 14*x + rate H 218*extraFar k + ∑ i ∈ range 14, charge H i ≤
      rate H 0 * 0.002 + ∑ i ∈ range k, charge H i := by
  induction k, ha using Nat.le_induction with
  | base =>
    have hem : under L S 14 = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp hh
      exact (he'.trans_lt (hs p hp).2).not_ge hh
    have h₀ : 0 < L := by linarith
    have hh : edge L 14 ≠ 0 := by unfold edge num; positivity
    have hf₀ : extraFar 14 = 0 := by norm_num [extraFar]
    simp only [target,room,mass,hem,sum_empty,div_self hh,log_one,zero_add,sub_zero,hf₀]
    linarith only [rates_le hf hk]
  | succ k ha ih =>
    have hi : k < 733 := hk
    have h₀ := mul_le_mul_of_nonneg_right (rates hf hi)
      (exact_room g hL hu hx he hs (k+1) (by omega))
    have add : rate H 218 * (extraFar (k+1)-extraFar k) =
        rate H k * (extraFar (k+1)-extraFar k) := by
      by_cases h : k = 218
      · rw [h]
      have heq : extraFar (k+1) = extraFar k := by
        unfold extraFar; split_ifs <;> first | rfl | omega
      rw [heq,sub_self,mul_zero,mul_zero]
    conv_rhs => rw [sum_range_succ]
    have h₁ := ih hi.le
    have h99 : 99 ≤ L := by linarith
    unfold room at h₁ h₀ ⊢
    linarith only [h₁,h₀,add,box_sum hw h99 hi,delta (j:=14) H h99 k]
set_option maxHeartbeats 5000000 in
theorem exact_grid (hw : Local L S w (t H)) (g : GRH) (hL : 105 ≤ L)
    (hu : 9.875 ≤ u) (hx : x ≤ 0.003) (he : x*u ≤ u-edge L 14)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p ∧ log p ≤ L/3) (he' : edge L 14 ≤ u) :
    ∑ q ∈ S, w q + rate (t H) 14*x + rate (t H) 218*0.000735 ≤
      ((fullPrice H:ℝ)-rebate H 14)/1000000 := by
  have hf := fit_at H
  have hh := t_pos H
  have hr : ∀ p ∈ S, Nat.Prime p ∧ u < log p := fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩
  have htt : under L S 733 = S := by
    rw [under,finish]
    exact filter_true_of_mem fun p hp => (hs p hp).2.2
  have hm := (exact_step hw hf g hL hu hx he hr he' 733 (by decide) le_rfl).trans (price hf hh)
  have h := mul_nonneg (rate_pos (t H) 733) (exact_room g hL hu hx he hr 733 (by decide))
  have hreb : rebate H 14 * (t H*D^2) ≤ ((List.range 14).map (cost (t H))).sum :=
    Nat.div_mul_le_self _ _
  have hb : (rebate H 14:ℝ)/1000000 ≤ ∑ i ∈ range 14, charge (t H) i := by
    rw [show ∑ i ∈ range 14, charge (t H) i =
        (((List.range 14).map (cost (t H))).sum:ℝ) / ((t H:ℝ)*1000000*D^2) from
      Medium.eq_cost_any (cost (t H)) _ _]
    apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hreb) (by positivity))
    push_cast
    have hD := D_pos
    exact le_of_eq (by field_simp)
  rw [target,htt] at hm
  have ht : extraFar 733 = 0.000735 := by norm_num [extraFar]
  rw [ht] at hm h
  linarith only [hm,h,hb]
end Cut12
namespace Late.Edge105
open ChenTent.Cut12
open ChenTent.Medium (edge)
open ChenTent.Late.Core (A)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s H j : ℕ}
open SignedReflection.Reciprocal.Window.Fast (D D_pos)
def credit (b : ℕ) : ℝ := (min b 2272:ℕ) / (1000000:ℝ)
def priceCode (b : ℕ) : ℕ := (257565 - 296*(min b 2272)/1000)/10
def feeAt (b : ℕ) : ℝ := priceCode b / 100000
lemma credit_nonneg (b : ℕ) : 0 ≤ credit b := by unfold credit; positivity
lemma credit_le (b : ℕ) : credit b ≤ 0.003 := by
  have hh : (↑(min b 2272):ℝ) ≤ 2272 := by exact_mod_cast min_le_right b 2272
  unfold credit
  linarith only [hh]
lemma floor_code (b : ℕ) : 25689 ≤ priceCode b := by
  unfold priceCode
  omega
lemma feeAt_pos (b : ℕ) : 0.20 ≤ feeAt b := by
  have h : (25689:ℝ) ≤ priceCode b := by exact_mod_cast floor_code b
  unfold feeAt
  linarith only [h]
private lemma rate_ge (n d : ℕ) (h : d * (t 106 * 1000000 * Window.Fast.D) ≤ 1000*Cut12.raw (t 106) n) :
    (d:ℝ)/1000 ≤ rate (t 106) n := by
  have ht : (0:ℝ) < t 106 := Nat.cast_pos.mpr (t_pos _)
  have hd := D_pos
  rw [rate,div_le_div_iff₀ (by norm_num) (by positivity),mul_comm (Cut12.raw (t 106) n:ℝ)]
  exact_mod_cast h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem credit_bound (b : ℕ) :
    ((fullPrice 106:ℝ)-rebate 106 14)/1000000 -
      rate (t 106) 14*credit b - rate (t 106) 218*0.000735 ≤ 2*feeAt b := by
  have h₀ : fullPrice 106 = 545893 := by decide +kernel
  have h₁ : rebate 106 14 = 30426 := by decide +kernel
  have h₂ := rate_ge 14 592 (by decide +kernel)
  have h₃ := rate_ge 218 485 (by decide +kernel)
  have ha : 257556*1000 ≤ 10000*priceCode b + 296*(min b 2272) := by
    unfold priceCode
    omega
  have hb : (257556:ℝ)*1000 ≤ 10000*priceCode b + 296*(↑(min b 2272):ℝ) := by exact_mod_cast ha
  rw [h₀,h₁]
  have hc := mul_le_mul_of_nonneg_right h₂ (credit_nonneg b)
  unfold credit at hc ⊢
  unfold feeAt
  push_cast at *
  linarith only [h₃,hb,hc]
theorem exact_interval (d : Cell) (hb : d.b = log N)
    (hz : d.Z ≤ d.Z) (hy : log N/3 ≤ d.Y)
    (hq : q ∈ d.short N) :
    Nat.Prime q ∧ d.Z < log q ∧ log q ≤ log N/3 := by
  rw [short,Q] at hq
  obtain ⟨hr,hpr,hz',-⟩ := mem_filter.mp hq
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hpr.pos
  have hu := (log_le_iff_le_exp hq₀).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans
      (Nat.floor_le (exp_pos _).le))
  exact ⟨hpr,hz.trans_lt ((lt_log_iff_exp_lt hq₀).mpr hz'),by linarith only [hu,hb,hy]⟩
set_option maxHeartbeats 5000000 in
theorem edge_price (g : GRH) (h : 105 ≤ log N) (hh : log N ≤ 106)
    (d : Cell) (hb : d.b = log N) (hz₀ : 9.875 ≤ d.Z) (b : ℕ)
    (hz : credit b*d.Z ≤ d.Z-edge (log N) 14) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * feeAt b := by
  have hL : 99 ≤ log N := by linarith
  have hU : log N ≤ 114 := by linarith
  have hH : log N ≤ ((106:ℕ):ℝ) := by norm_num; exact hh
  have hn : 0 < N := by have := Core.Chord.large_nat_edge (N:=N) hL; omega
  have hf := fit_at 106
  have hmax := t_bound hU hH
  have hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p := by
    intro p hp
    obtain ⟨_,hpr,hlo,-⟩ := mem_filter.mp hp
    exact ⟨hpr,hy.trans_lt hlo⟩
  have hy' : log N/3 ≤ d.Y := by linarith only [hy,d.hpos]
  have hshort : ∀ q ∈ d.short N, Nat.Prime q ∧ d.Z < log q ∧ log q ≤ log N/3 :=
    fun _ hq => exact_interval d hb le_rfl hy' hq
  let w := fun q => log N / 4 * longMass d N q / ((N:ℝ)/12)
  have hN : (0:ℝ) < N := by positivity
  have hw : Local (log N) (d.short N) w (t 106) := by
    intro q hq i hi hlu hhu
    have ha : 33 ≤ log N / 3 := by linarith
    obtain ⟨hk,hk',-⟩ := fee hf hi ha hmax
    obtain ⟨hc,hw⟩ := box hf ha hmax hi hlu hhu
    unfold w
    rw [div_le_iff₀ (by positivity),mul_comm _ ((N:ℝ)/12)]
    exact (Edge12.per_prime g hn hL hU (hshort q hq).1 (hshort q hq).2.2 hk hk' hc d hs).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have he : edge (log N) 14 ≤ d.Z := by
    linarith only [hz,mul_nonneg (credit_nonneg b) (by linarith only [hz₀] : 0 ≤ d.Z)]
  have hx := exact_grid hw g h hz₀ (credit_le b) hz hshort he
  have h₁ : ∑ q ∈ d.short N, w q ≤ 2*feeAt b := by linarith only [hx,credit_bound b]
  have he : d.tL N (fun _ => 1) = ∑ q ∈ d.short N, log N / 4 * longMass d N q := by
    rw [tL_eq,hb,mul_sum]
    simp only [longMass,Nat.cast_mul,mul_one]
  unfold w at h₁
  rw [←sum_div,div_le_iff₀ (by positivity),←he] at h₁
  linarith only [h₁]
end Late.Edge105
end ChenTent
namespace SignedReflection.Reciprocal.S09
namespace Cent
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def ratioFee (_b : ℕ) : ℝ := 1.00087
def scaler (_b : ℕ) (N : ℕ) (c : Cell) := scaleLow N c
def normal (z : OpeningGroup) : OpeningGroup := { z with G := z.G-824, b := 6*z.b }
def priceCode (b : ℕ) (_H : ℕ) := ChenTent.Late.Edge105.priceCode b
def feeAt (b : ℕ) (H : ℕ) : ℝ := priceCode b H / 100000
def allowance (_b : ℕ) : ℝ := 1.272
lemma feeAt_pos (b H : ℕ) : 0.20 ≤ feeAt b H := ChenTent.Late.Edge105.feeAt_pos b
lemma fee_pos (b : ℕ) (H : ℕ) : 0 < feeAt b H := lt_of_lt_of_le (by norm_num) (feeAt_pos b H)
variable {b : ℕ}
structure Scene (b : ℕ) (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 105 ≤ log N
  limited : log N ≤ 106
  top : c.b = log N
  width : c.h = 1/96
  start : 281/3000 * log N ≤ c.Z
  stop : c.Z ≤ 0.09405 * log N
  zmin : 9.875 ≤ c.Z
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.126 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
  above : 17 ≤ ξ
  exactCut : ChenTent.Late.Edge105.credit b*c.Z ≤ c.Z-ChenTent.Medium.edge (log N) 14
namespace Scene
variable (d : Scene b N c ξ)
include d
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ allowance b := by
  have hu : log N / 3 ≤ c.Y := by linarith only [d.floor,d.width]
  unfold allowance
  apply ChenTent.Late.Edge99.short_mass_at G c d.top (by linarith only [d.large]) d.zmin
    d.start hu (by norm_num) (by norm_num)
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num :
    (0:ℝ) ≤ 1.272 - 0.002) 11)
  norm_num [Finset.sum_range_succ,Nat.factorial]
set_option maxHeartbeats 5000000 in
lemma input (G : GRH) {H : ℕ} (_hh : log N ≤ H) : MidInput c N (P ξ) (scaler b N c) (feeAt b H) := by
  have hL : 99 ≤ log N := by linarith only [d.large]
  have hn : 0 < N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [hL]); omega
  have hz : 9.875 ≤ c.Z := d.zmin
  have hcut : 2 ≤ c.z := cut_big hz
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have hm : c.Z ≤ ξ := by linarith [d.early,d.stop]
  have hw : ξ ≤ c.Y-c.h := by linarith [d.floor,d.late]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => Grid.mem_P_seven hξ
  refine ⟨hn,by linarith,by linarith [d.top],feeAt_pos b H,hcut,hm.trans hw,
    by linarith [d.top,d.floor,d.width],P_seven_nodup ξ,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,?_,?_,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Grid.v_lower G hξ) (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [d.late,hL]
  · exact S09.scaleLow_pos G c hz N
  · rw [mul_comm]
    exact ChenTent.Late.Edge105.edge_price G d.large d.limited c d.top hz b d.exactCut d.floor
  · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
end Scene
end
section
variable {b : ℕ}
section
def ratioCode (_b : ℕ) : ℕ := 100087
lemma m_repr (b : ℕ) (H : ℕ) : (priceCode b H:ℝ) = feeAt b H * 100000 := by
  unfold feeAt; ring
lemma ratio_repr (b : ℕ) : (ratioCode b:ℝ) = ratioFee b * 100000 := by
  norm_num [ratioFee,ratioCode]
def discount (_b : ℕ) : ℝ := 0.997287
lemma discount_nonneg (b : ℕ) : 0 ≤ discount b := by norm_num [discount]
lemma gain (d : Scene b N c ξ) : log N - 0.28768 ≤ discount b * c.b := by
  norm_num [discount]
  linarith only [d.top,d.limited]
lemma fee_weight {M A : ℝ} (d : Scene b N c ξ) (G : GRH) (hm : 0 ≤ M) (ha : 0 ≤ A) :
    discount b * (scaler b N c * v (P ξ ++ seven) * M * (1+A) / V N c.z) ≤
      ratioFee b*M*c.Z/ξ*(1+A) := by
  have hz : 9.875 ≤ c.Z := d.zmin
  have hξ := d.above
  have hp : 0 ≤ M*c.Z/ξ*(1+A) := by
    have hx : 0 ≤ ξ := by linarith
    have hy : 0 ≤ c.Z := by linarith
    positivity
  apply (mul_le_mul_of_nonneg_left (S09.scaleLow_ratio G c hz hξ hm ha N)
    (discount_nonneg b)).trans
  norm_num [discount,ratioFee]
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [hp]
def Adequate (b : ℕ) (_N : ℕ) (z : OpeningGroup) : Prop :=
  val z.m ≤ feeAt b z.H ∧ allowance b ≤ val z.W ∧ 99 ≤ z.H
theorem adequate_low (hn : 100000*z.m ≤ 25689*S ∧ 1272*S ≤ 1000*z.W ∧ 99 ≤ z.H)
    (b : ℕ) : Adequate b N z := by
  have hh := hn.1.trans (Nat.mul_le_mul_right S (ChenTent.Late.Edge105.floor_code b))
  have he : (100000:ℝ)*z.m ≤ priceCode b z.H*S := by unfold priceCode; exact_mod_cast hh
  have hw : (1272:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hn.2.1
  rw [m_repr] at he
  refine ⟨?_,?_,hn.2.2⟩
  · rw [val,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
  · rw [allowance,val,le_div_iff₀ SpectralChen.Lanes.positive]
    linarith only [hw]
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma foundation (G : GRH) (e : Central3.Entry r (normal z)) (hl : r.left ≤ log N)
    (hu : log N ≤ (r.hi:ℝ)/128) (hy : c.Y = (r.iy:ℝ)/128) (hS : allowance b ≤ val z.W)
    (hg : (z.G:ℝ)/z.d ≤ (↑(normal z).G:ℝ)/z.d + 3.21875)
    (hm : 0 < val z.m) (hM : Adequate b N z) :
    Central3.Plan c N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) (val z.m) (feeAt b z.H) := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  refine Central3.Plan.narrow G G.complete (by linarith only [hL]) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width ?_ ?_ ?_ ?_ ?_ ?_ hm hM.1
  · unfold Cell.lo; linarith [d.floor,d.large]
  · unfold Cell.U; linarith [d.top,d.ceil,d.stop]
  · unfold Cell.hi Cell.U Cell.lo; linarith [d.top,d.width,d.floor,d.start]
  · linarith [d.top,d.ceil]
  · linarith [d.start]
  · change (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256-c.b+2*c.Y+3.21875
    have hh := e.gap
    change ((normal z).G:ℝ)/z.d ≤ _ at hh
    linarith only [hg,hh,d.top,hu,hy]
end Scene
end
section
def tr (z : OpeningGroup) (k t : ℕ) := fetch (Central5.terminal z true (depth z) t).u k
def certificate5 (z : OpeningGroup) := checkTables z.K z.n && Central5.verified z true
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem adjusted {R : ℕ} (G : GRH) (e : Central3.Entry r (normal z))
    (hv : z.valid = true) (hi : (certificate5 z) = true) (hd : z.K ∣ 32) (hz : z.d = 256)
    (ha : Central5.accept z true (depth z) R = true)
    (hle : t ≤ R) (hp : pays (Grid.extra z.K t) = true) (hk : r.k z < z.n)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (d : Scene b N c ((t:ℝ)/z.K))
    (hy : c.Y = (r.iy:ℝ)/128) (hS : allowance b ≤ val z.W) (hpay : Adequate b N z) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      ratioFee b*(feeAt b z.H)*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 17 ≤ (t:ℝ)/z.K := d.above
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hN : log N ≤ (z.H:ℝ) := hu.trans (show (r.hi:ℝ)/128 ≤ z.H from e.hi)
  have h := d.input G hN
  have hz5 : 5 ≤ c.z := by
    unfold Cell.z
    linarith only [Real.add_one_le_exp c.Z,d.zmin]
  have hg : (z.G:ℝ)/z.d ≤ (↑(normal z).G:ℝ)/z.d + 3.21875 := by
    have hs : (z.G:ℝ) ≤ (↑(normal z).G:ℝ)+824 := by
      exact_mod_cast (show z.G ≤ (normal z).G+824 by unfold normal; simp; omega)
    rw [hz,Nat.cast_ofNat]
    linarith only [hs]
  have p := d.foundation G e hl hu hy hS hg e.hm hpay
  obtain ⟨htab,hcert⟩ := Bool.and_eq_true _ _ |>.mp hi
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (scaler b N c)) ((feeAt b z.H)/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (Central5.initial z true)) :=
    Central5.reflected_plan hv htab hcert h hz5 p (SpectralChen.Lanes.split hx)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [hN,hl]
  have htrans := Central5.transfer (ref := true) G hv htab hcert hd
    (by linarith only [hx] : 4.875 ≤ (t:ℝ)/z.K) (r:=t) rfl ht
    ha hle hp (div_pos (fee_pos b z.H) (by norm_num) : (0:ℝ) < (feeAt b z.H)/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.cut_triple99 hn (by linarith only [d.large]) (discount_nonneg b) (gain d) d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [Central5.result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (fee_weight d G (fee_pos b z.H).le (val_nonneg _))
end
end
section
def limitCost (_strong : ℕ) : ℕ := 9931315
def paid (D X A Z K T H : ℕ) (strong : ℕ) : Bool :=
  decide (10000000*(2*D*S+X)*(1000*128*T) + 2*ratioCode strong*priceCode strong H*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(1000*128*T))
theorem cost {D X A Z K T H : ℕ} {b : ℕ} (_hk : 0 < K) (ht : 0 < T)
    (hb : paid D X A Z K T H b = true) :
    val D + units X / 2 +
      ratioFee b*feeAt b H*((Z:ℝ)/128)/((T:ℝ)/K)*(1+val A) ≤
      (limitCost b:ℝ)/10000000 := by
  rw [paid, decide_eq_true_eq] at hb
  have hc : (10000000:ℝ)*(2*D*S+X)*(1000*128*T) + 2*(ratioCode b:ℝ)*priceCode b H*S*Z*K*((S:ℝ)+A)
      ≤ 2*(limitCost b:ℝ)*(S:ℝ)^2*(1000*128*T) := by exact_mod_cast hb
  rw [m_repr,ratio_repr] at hc
  have hs := SpectralChen.Lanes.positive
  unfold units val
  field_simp
  linarith only [hc]
open SignedReflection.Packets.HalfLine.TFinite
def claim (N : ℕ) : Prop := (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
set_option maxHeartbeats 5000000 in
theorem lower {b : ℕ} (hn : 4 ≤ N) (d : Scene b N c ξ)
    (h : (1-(limitCost b:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*(log N-0.6931)/3)) : claim N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [d.large]
  have hz : 9.875 ≤ c.Z := d.zmin
  have hz' : c.Z ≤ Grid.stop := by linarith only [d.stop,d.limited,Grid.stop_bounds.1]
  have hv : 0.740017 ≤ V N c.z * c.Z := by
    rw [mul_comm]
    exact (Ratio.cut_value_lower hz hz').trans
      (mul_le_mul_of_nonneg_left (Grid.v_le_V hz N) (by linarith only [hz]))
  have hv' : 0.740017 ≤ V N c.z * (0.09405*log N) :=
    hv.trans (mul_le_mul_of_nonneg_left d.stop (V_pos _ _).le)
  have h₀ := mul_le_mul_of_nonneg_left
    (show log N-0.6931 ≤ 0.99347 * log N by linarith only [d.limited])
    (Nat.cast_nonneg (α:=ℝ) (ChenMiddle.count N))
  have h₁ : (1-(limitCost b:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*0.99347*log N/3) := by linarith only [h,h₀]
  rw [Rows.B] at h₁
  norm_num [limitCost] at h₁
  apply (div_lt_iff₀ (by positivity : 0 < 74*(log N)^2)).mpr
  linarith only [mul_le_mul_of_nonneg_left hv' hn'.le,
    mul_le_mul_of_nonneg_right h₁ hl.le,hn']
end
section
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item reaches reaches_spec)
section
def height (z : OpeningGroup) : ℕ := (193*z.H+263)/80
lemma height_upper (h : 0 < z.H) : height z ≤ 6*z.H := by
  unfold height; omega
lemma height_lower (z : OpeningGroup) : 2.4125 * (z.H:ℝ) + 2.3 ≤ height z := by
  have he : 193*z.H+184 ≤ 80*height z := by unfold height;omega
  have hh : 193*(z.H:ℝ)+184 ≤ 80*height z := by exact_mod_cast he
  linarith only [hh]
def accepts (z : OpeningGroup) (L R : ℕ) :=
  decide (z.K ∣ 32 ∧ 1272*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) &&
  (normal z).valid && z.valid && (certificate5 z) && TFlex.verified z (height z) &&
  TFlex.accept z (height z) (depth z) L && Central5.accept z true (depth z) R
def shape (b : ℕ) (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 105*128 ≤ r.lo ∧ r.hi ≤ 106*128 ∧ 281*r.hi ≤ 3000*r.iz ∧ 100000*r.iz ≤ 9405*r.lo ∧
      r.hi+4 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 63*r.hi*z.K ≤ 500*128*t ∧ 5*128*t ≤ r.lo*z.K ∧
      17*z.K ≤ t ∧ 3000*(min b 2272)*r.iz+281*1000000*r.hi ≤ 3000*1000000*r.iz)
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : ℕ) :=
  paid (TFlex.minus r z (height z)) (TFlex.debit r z (height z)) (tr z (r.k z) t) r.iz z.K t z.H b
def pick (r : Row) (_b : ℕ) := 1000000*(3000*r.iz-281*r.hi)/(3000*r.iz)
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : ℕ) (it : Item) :=
  Central3.chkAux it.1 (normal z) && Cent.shape (pick it.1 b) z it.1 it.2 L R &&
  pays (Grid.extra z.K (it.1.lower z)) && pays (Grid.extra z.K it.2) &&
  antiCheck z.n (TFlex.one it.1 z (height z)) && receipt z it.1 it.2 (pick it.1 b)
def validBook (z : OpeningGroup) (L R : ℕ) (b : ℕ) (xs : List Item) :=
  accepts z L R && reaches (128*z.H) (128*z.lo) xs && xs.all (rowCheck z L R b)
end
section
variable {L R i j : ℕ} {x y : Pair} {b : ℕ} {xs ys : List Item}
def prJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt false,depth z,z.K,TFlex.initial z (height z)⟩
def refJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt true,depth z,z.K,Central5.initial z true⟩
def localRead (z : OpeningGroup) (L R : ℕ) (b : ℕ) (r : Row) (t : ℕ) (a d : Pair) :=
  Central3.chkAux r (normal z) && Cent.shape (pick r b) z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t z.H (pick r b)
def resumeCheck (z : OpeningGroup) (L R : ℕ) (b : ℕ) (i : ℕ) (x : Pair)
    (j : ℕ) (y : Pair) (xs : List Item) :=
  xs.all fun p =>
    let r := p.1
    let t := p.2
    decide (i ≤ (prJob z).len (r.lower z) ∧ j ≤ (refJob z).len t) &&
      localRead z L R b r t ((prJob z).resume i x (r.lower z))
        ((refJob z).resume j y t)
def RowsOK (z : OpeningGroup) (L R : ℕ) (b : ℕ) (xs : List Item) :=
  xs.all (rowCheck z L R b) = true
theorem restart (hp : (prJob z).Point i x) (hq : (refJob z).Point j y)
    (hv : resumeCheck z L R b i x j y xs = true) :
    RowsOK z L R b xs := by
  apply List.all_eq_true.mpr
  rintro ⟨r,t⟩ h
  have ha := List.all_eq_true.mp hv (r,t) h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨hi,hj⟩,hr⟩ := ha
  rw [hp.finish hi,hq.finish hj] at hr
  exact hr
set_option maxRecDepth 65536 in
theorem RowsOK.entire (f : RowsOK z L R b xs)
    (hp : (prJob z).Point ((prJob z).len L) x)
    (hq : (refJob z).Point ((refJob z).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 1272*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) = true)
    (hn : (normal z).valid = true) (hv : z.valid = true) (hc : (certificate5 z) = true) (hc' : TFlex.verified z (height z) = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hs,hn⟩,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
section
variable {L R : ℕ} {b : ℕ}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma scene_of_shape (e : Central3.Entry r (normal z)) (hs : Cent.shape b z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene b N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 := by
  unfold Cent.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX,htop,hcredit⟩ := of_decide_eq_true hs
  have ha' : (105:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 106*128 := by exact_mod_cast hlim
  have hz' : (281:ℝ)*r.hi ≤ 3000*r.iz := by exact_mod_cast hz
  have hz₂' : (100000:ℝ)*r.iz ≤ 9405*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+4 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (63:ℝ)*r.hi*z.K ≤ 500*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 105 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/96,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · change 281/3000 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.09405 * log N; linarith only [hl,hz₂']
  · exact e.zmin
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/96; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
  · rw [le_div_iff₀ hk]
    exact_mod_cast htop
  · have he : (3000:ℝ)*(↑(min b 2272):ℝ)*r.iz+281*1000000*r.hi ≤
        3000*1000000*r.iz := by exact_mod_cast hcredit
    change ((↑(min b 2272):ℝ)/1000000)*((r.iz:ℝ)/128) ≤
      (r.iz:ℝ)/128-ChenTent.Medium.edge (log N) 14
    norm_num [ChenTent.Medium.edge,ChenTent.Medium.num] at he ⊢
    linarith only [he,hu]
lemma scene_win (d : Scene b N c ξ) : 1 ≤ c.z ∧ c.z ≤ c.y ∧ (N:ℝ) ≤ c.z*c.y^3 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega)
  unfold Cell.z Cell.y
  have hZ : 0 ≤ c.Z := by linarith only [d.large,d.start]
  refine ⟨one_le_exp_iff.mpr hZ,exp_le_exp.mpr c.zy,?_⟩
  rw [← Real.exp_nat_mul,← exp_add,← log_le_iff_le_exp hp]
  norm_num
  linarith only [hZ,d.floor,d.width]
lemma factors (h : accepts z L R = true) :
    z.K ∣ 32 ∧ 1.272 ≤ val z.W ∧ z.d = 256 ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hd,hm⟩ := h.1.1.1.1.1.1
  have hw' : (1272:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hw
  have hS := SpectralChen.Lanes.positive
  refine ⟨hk,?_,hd,hm⟩
  · rw [val,le_div_iff₀ hS]; linarith only [hw']
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma verified_inputs (G : GRH) (hreg : Adequate (pick r b) N z) (h : accepts z L R = true)
    (hc : rowCheck z L R b (r,t) = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    Central3.Entry r (normal z) ∧ TFlex.Fact N r (normal z) (height z) ∧ ∃ c, Scene (pick r b) N c ((t:ℝ)/z.K) ∧
      c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 ∧
      val (TFlex.minus r z (height z)) + units (TFlex.debit r z (height z))/2 +
        Cell.tTripleWeight N c.z c.y / B .first N c.z ≤ (limitCost (pick r b):ℝ)/10000000 := by
  obtain ⟨hk,_,hd,hm⟩ := factors h
  simp only [rowCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨he,hf⟩,hp⟩,hq⟩,hi⟩,hb⟩ := hc
  have e := Central3.entry_of he
  obtain ⟨c,d,hZ,hY⟩ := scene_of_shape e hf hl hu
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := of_decide_eq_true hf
  simp only [accepts,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_,hnorm⟩,hv⟩,hcert⟩,hval⟩,ha⟩,ha'⟩ := h
  have htab := (Bool.and_eq_true _ _ |>.mp hcert).1
  refine ⟨e,TFlex.verified_fact99 (z:=normal z) G (height_upper hm) hnorm htab hval ha h₁ hp hk e h₃ h₄ hi,c,d,hZ,hY,?_⟩
  have hx := adjusted G e hv hcert hk hd ha' h₂ hq h₄ hn hl hu d hY hreg.2.1 hreg
  rw [hZ] at hx
  apply (add_le_add le_rfl hx).trans
  exact cost (H:=z.H) (K:=z.K) e.hk h₅ hb
end
section
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : ℕ} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : ∀ b, Adequate b N z)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines (hreg (pick r b)) h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  obtain ⟨hp,hd⟩ := TFlex.ordinary_book_low (z:=normal z) ChenTent.lines he hn
    (factors h₁).1 e ha hb (height_lower z) hf
  change B .first N (exp (r.iz/128)) * (1 - val (TFlex.minus r z (height z))) ≤ _ at hp
  have hz' : c.z = exp (r.iz/128) := congrArg exp hz
  have hy' : c.y = exp (r.iy/128) := congrArg exp hy
  change tDebit N (exp (r.iz/128)) (exp (r.iy/128)) ≤ B .first N (exp (r.iz/128)) * (units (TFlex.debit r z (height z))/2 + _) at hd
  rw [←hz'] at hp hd
  rw [←hy'] at hd
  have hB := B_pos hn Rows.Window.first c.z
  have hh := mul_le_mul_of_nonneg_right hcost hB.le
  rw [add_mul,div_mul_cancel₀ _ hB.ne'] at hh
  apply lower hn d
  apply le_trans _ (TFinite.tNet_to_count_cut6931 hn (scene_win d))
  linarith only [hh,hp,hd]
end
end
end Cent
namespace Ratio
open Real Targets Finset Clock SpectralChen.Intervals.Rows.Ordered SpectralChen.Resolvent
variable {x y : ℝ}
set_option maxHeartbeats 5000000 in
private theorem product_lower_cut {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ p ∈ S, r+1 ≤ (p:ℝ)) :
    1 - (S.card:ℝ)/r ≤ ∏ p ∈ S, (1-(1 / ((p:ℝ)-1))) := by
  have hr0 : 0 < r := by linarith
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hh := h p (mem_insert_self ..)
    have hl : 1/r ≥ (1 / ((p:ℝ)-1)) := one_div_le_one_div_of_le hr0 (by linarith)
    have hu : (1 / ((p:ℝ)-1)) ≤ 1 := hl.trans ((div_le_one hr0).mpr hr)
    have ht := ih fun q hq => h q (mem_insert_of_mem hq)
    have hn' : 0 ≤ (S.card:ℝ)/r := by positivity
    have hp : 0 ≤ (1 / ((p:ℝ)-1)) := div_nonneg (by norm_num) (by linarith)
    rw [prod_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_div]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu),mul_nonneg hp hn',hl]
private def wheel : List ℕ := ((List.range 439).map (19000+·)).filter fun p =>
  decide (Nat.Coprime p (Nat.factorial 140))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
private lemma first_count : wheel.toFinset.card ≤ 45 := by
  apply (List.toFinset_card_le _).trans
  decide +kernel
lemma first_limit : exp 9.875 < 19439 := by
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2^57/19439^4)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  push_cast at h
  apply (lt_log_iff_exp_lt (by norm_num)).mp
  linarith only [h,log_two_gt_d9]
set_option maxHeartbeats 5000000 in
theorem first_precise : 0.740841 ≤ value 9.875 := by
  let x : ℝ := 9.875
  let s := (P x ++ seven).toFinset
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp x :=
    (Grid.mem_P_seven (show 9.875 ≤ x from le_rfl)).mp (List.mem_toFinset.mp hp)
  let a := s.filter (fun p => p ≤ 18999)
  let b := s.filter (fun p => ¬p ≤ 18999)
  have h₁ := Grid.small_lower a (fun p hp => by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1,(hs p h).2.1,h'⟩)
  have h₂ (p : ℕ) (hp : p ∈ b) : p ∈ wheel.toFinset := by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    obtain ⟨hpr,_,hx⟩ := hs p h
    have ht : p < 19439 := by exact_mod_cast hx.trans_lt first_limit
    have hr : Nat.Coprime p (Nat.factorial 140) :=
      hpr.coprime_iff_not_dvd.mpr fun hd => by
        have hmin := (hpr.dvd_factorial).mp hd
        omega
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_map.mpr
      ⟨p-19000,List.mem_range.mpr (by omega),by omega⟩,decide_eq_true hr⟩)
  have hc : (b.card:ℝ) ≤ 45 := by
    exact_mod_cast (card_le_card (show b ⊆ _ from fun _ h => h₂ _ h)).trans first_count
  have hb : 1-45/18999 ≤ W b := by
    have hx := product_lower_cut (S:=b) (r:=18999) (by norm_num) (fun p hp => by
      have hl : 19000 ≤ p := Nat.lt_of_not_ge (mem_filter.mp hp).2
      exact_mod_cast hl)
    apply le_trans _ hx
    linarith only [hc]
  have he : W a * W b = W s := prod_filter_mul_prod_filter_not _ _ _
  rw [value,v_eq_W]
  change 0.740841 ≤ 9.875*W s
  rw [←he]
  linarith only [mul_le_mul h₁ hb (by norm_num) (by linarith only [h₁])]
lemma first_ratio (g : GRH) (hy : 17 ≤ y) : (1-0.001552)*value y ≤ value 9.875 := by
  linarith only [first_precise,Cut.upper_cut g hy]
end Ratio
section
open SpectralChen.Resolvent SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos)
open SignedReflection.Reciprocal.Clock (P)
open Real Targets
variable {M ξ A : ℝ}
theorem scale_first (G : GRH) (c : Cell) (hz : c.Z = 9.875) (hx : 17 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) :
    scaleLow N c * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      1.00246*M*c.Z/ξ*(1+A) :=
  scale_relative_cut_low (a:=1.00090) (b:=1.00246) (e:=0.001552)
    G c hz.ge hx hm ha N (by norm_num) (by norm_num) (by rw [hz]; exact Ratio.first_ratio G hx)
end
end SignedReflection.Reciprocal.S09
namespace ChenTent.Late.Core.Chord
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
variable {u v a R E : ℝ}
lemma shifted_row (u v : ℝ) (hv : u ≤ v) (hu : 0 < u)
    (N q r : ℕ) (S : Finset ℕ) : Twelve.row v N q S r ≤ Twelve.row u N q S r := by
  unfold Twelve.row test
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (theta_nonneg _)
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (J_nonneg _ _) (by positivity)
    (by linarith))
set_option maxHeartbeats 5000000 in
theorem shifted_general (hv : 0 < v) (hθ : Theta u) (ha : Band a) (hR : 0 < R)
    (S : Finset ℕ) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test v a R p) ≤ (1.00012 + 0.833764/(2*v))/6*R := by
  by_cases h : exp u ≤ R
  · have ha' := ha.pos
    have hc : a*R ≤ R/4 := by linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le]
    have hh := (theta_slab ha hR S).trans (slab_price hθ (mul_pos ha' hR) hc h)
    have hj := (theta_slabJ ha hR S).trans (slabJ_price hθ (mul_pos ha' hR) hc h)
    have h₁ : (∑ p ∈ S, H a (p/R)*thetaWeight 1 p) ≤ 1.00012/6*R := by
      apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
      linarith only [hh,mul_le_mul_of_nonneg_right hc (sq_nonneg (a*R))]
    have h₂ : (∑ p ∈ S, J a (p/R)*thetaWeight 1 p) ≤ 0.833764/6*R := by
      apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
      linarith only [hj,mul_le_mul_of_nonneg_right hc (sq_nonneg (a*R)),
        mul_nonneg (sq_nonneg (a*R)) hR.le]
    simp_rw [test,add_mul,div_mul_eq_mul_div (J _ _) _ (thetaWeight _ _)]
    rw [sum_add_distrib,←sum_div]
    exact (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ 2*v))).trans_eq
      (by ring)
  rw [sum_eq_zero (fun p hp => test_zero ha hR ((not_le.mp h).trans (hs p hp)).le)]
  positivity
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
set_option maxHeartbeats 5000000 in
lemma symmetric_bound (d : Cell) (hv : Band (alpha N)) (hn : 0 < N) (hq : q.Prime) (hb : 0 ≤ B (log N) q)
    (hu : 0 < u) (huv : u ≤ v) (hden : 2*v ≤ max (2*u) (B (log N) q-1.387)) (hr : r.Prime) (hs : s.Prime) (hrL : u ≤ log r) (hsL : u ≤ log s) :
    B (log N) q * (d.G (log r) * d.G (log s) * H (alpha N) ((q:ℝ)*r*s/N)) ≤
      test v (alpha N) (scale N q r) s + test v (alpha N) (scale N q s) r := by
  let x := (q:ℝ)*r*s/N
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hw : d.G (log r)*d.G (log s)*H (alpha N) x ≤ H (alpha N) x :=
    mul_le_of_le_one_left (H_bounds _ _).1
      ((mul_le_of_le_one_right (d.G_bounds _).1 (d.G_bounds _).2).trans (d.G_bounds _).2)
  apply le_trans (mul_le_mul_of_nonneg_left hw hb)
  have hx₁ : (s:ℝ)/scale N q r = x := scale_eq hn hq hr s
  have hx₂ : (r:ℝ)/scale N q s = x := by
    rw [scale_eq hn hq hs]
    unfold x
    ring
  rw [test,test,theta_prime hr,theta_prime hs,hx₁,hx₂]
  by_cases hz : H (alpha N) x = 0
  · simp [hz,J_zero hz]
  have he : B (log N) q = log r + log s - log x := by
    unfold B x
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  have hx : 1/4 ≤ x := by
    by_contra! h
    apply hz
    change shape ((1-x)/alpha N) = 0
    exact shape_zero (Or.inr ((le_div_iff₀ hv.pos).mpr (by linarith only [h,hv.hi])))
  have hlog := log_le_log (by norm_num : (0:ℝ)<1/4) hx
  have ht : 2*v ≤ log r+log s := hden.trans (max_le
    (by linarith only [hrL,hsL]) (by linarith only [log_14,he,hlog]))
  have hv' : 0 < v := hu.trans_le huv
  have hm : J (alpha N) x ≤ J (alpha N) x/(2*v)*(log r+log s) := by
    calc
      _ = J (alpha N) x/(2*v)*(2*v) := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ht
        (div_nonneg (J_nonneg _ _) (by positivity))
  rw [he]
  linarith only [chord hv x,hm]
open ChenTent.Medium (num edge)
def span (i : ℕ) : ℕ := max 2000 (2956-num i)
def shifted (u : ℝ) (i : ℕ) := u*(span i:ℝ)/2000
lemma span_low (i : ℕ) : (2000:ℝ) ≤ span i := by
  exact_mod_cast (le_max_left 2000 (2956-num i))
lemma span_high (i : ℕ) : (span i:ℝ) ≤ 2690 := by
  exact_mod_cast (show span i ≤ 2690 by unfold span num; omega)
lemma shifted_lo (i : ℕ) (hu : 0 < u) : u ≤ shifted u i := by
  unfold shifted
  linarith only [mul_le_mul_of_nonneg_left (span_low i) hu.le]
set_option maxHeartbeats 5000000 in
lemma shifted_hi {L : ℝ} (hL : 99 ≤ L) (i q : ℕ) (he : log q ≤ edge L (i+1)) :
    2*shifted (A L) i ≤ max (2*A L) (B L q-1.387) := by
  by_cases h : 2956-num i ≤ 2000
  · apply le_max_of_le_left
    unfold shifted span
    rw [max_eq_left h]
    push_cast
    linarith
  · apply le_max_of_le_right
    unfold shifted span
    rw [max_eq_right (by omega : 2000 ≤ 2956-num i),Nat.cast_sub (by omega : num i ≤ 2956)]
    have hi : (num (i+1):ℝ) = num i+1 := by exact_mod_cast (show num (i+1) = num i+1 by unfold num;omega)
    unfold edge at he
    rw [hi] at he
    unfold A B
    push_cast
    linarith only [he,hL]
lemma full_ge_split (hu : 33 ≤ u) (hh : u ≤ 38) (i : ℕ) :
    1.008 ≤ full (shifted u i) := by
  have hp : 0 < shifted u i := lt_of_lt_of_le (by linarith) (shifted_lo i (by linarith))
  have hm := mul_le_mul_of_nonneg_left (span_high i) (show 0 ≤ u by linarith)
  rw [full,←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  unfold shifted
  linarith only [hm,hh]
def priceAt_split (u k : ℝ) (i : ℕ) := full (shifted u i) - 0.720*k/u
set_option maxHeartbeats 5000000 in
theorem row_cut_split (i : ℕ) (hθ : Theta (A (log N))) (hE : 0 ≤ E)
    (ht2 : T2 (A (log N)) E) (hn : 0 < N) (hL : 99 ≤ log N) (hU : log N ≤ 114)
    (hq : q.Prime) (hlog : log q ≤ log N / 3)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 33)
    (hc : k*((B (log N) q-A (log N))/A (log N))*
      (log ((B (log N) q-A (log N))/A (log N))+E) ≤ 1) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ A (log N) < log p) :
    (∑ r ∈ S, ∑ s ∈ S, test (shifted (A (log N)) i) (alpha N) (scale N q r) s) ≤
      priceAt_split (A (log N)) k i/6 * ((N:ℝ)/q) * (log ((B (log N) q - A (log N))/A (log N)) + E) := by
  let u := A (log N)
  let b := B (log N) q - u
  have ha := band (large_nat_edge hL)
  have hu : 33 ≤ u := by unfold u A; linarith
  have hu' : u ≤ 38 := by unfold u A; linarith
  have hb : u ≤ b := by unfold b B u A; linarith
  let C := ((N:ℝ)/q)/6
  let f := Twelve.row (shifted u i) N q S
  have hf (r : ℕ) : f r ≤ Twelve.row u N q S r :=
    shifted_row u _ (shifted_lo i (by linarith)) (by linarith) N q r S
  have c : Twelve.Costs S C u b k E := ⟨by unfold C; positivity,
    hE,ht2,hu,hb,hk,hk',hc,hs⟩
  have h0 := Twelve.start S f C u b k E
  have h1 := Twelve.step c h0 (w:=0.01879) (D':=0.005404) (d:=0.2876)
    (fun r hr hd => (hf r).trans (Twelve.row_zero ha hn hq hs (hs r hr).1 hd))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := Twelve.step c h1 (w:=0.05595) (D':=0.0193401) (d:=0.37503)
    (fun r hr hd => (hf r).trans (Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit1 (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := Twelve.step c h2 (w:=0.1088) (D':=0.0424318) (d:=0.43693)
    (fun r hr hd => (hf r).trans (Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit2 (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := Twelve.step c h3 (w:=0.17609) (D':=0.0756905) (d:=0.49426)
    (fun r hr hd => (hf r).trans (Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit3 (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := Twelve.step c h4 (w:=0.25731) (D':=0.120316) (d:=0.54944)
    (fun r hr hd => (hf r).trans (Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit4 (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := Twelve.step c h5 (w:=0.35195) (D':=0.177453) (d:=0.60373)
    (fun r hr hd => (hf r).trans (Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit5 (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := Twelve.step c h6 (w:=0.46002) (D':=0.2485349) (d:=0.65774)
    (fun r hr hd => (hf r).trans (Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit6 (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := Twelve.step c h7 (w:=0.56184) (D':=0.3211111) (d:=0.71279)
    (fun r hr hd => (hf r).trans (Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit7 (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := Twelve.step c h8 (w:=0.6539) (D':=0.3918463) (d:=0.76836)
    (fun r hr hd => (hf r).trans (Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit8 (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := Twelve.step c h9 (w:=0.73569) (D':=0.4593623) (d:=0.82548)
    (fun r hr hd => (hf r).trans (Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit9 (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := Twelve.step c h10 (w:=0.8069) (D':=0.5223297) (d:=0.88425)
    (fun r hr hd => (hf r).trans (Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit10 (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := Twelve.step c h11 (w:=0.86796) (D':=0.5800161) (d:=0.94475)
    (fun r hr hd => (hf r).trans (Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit11 (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 := Twelve.step c h12 (w:=full (shifted u i)) (D':=0.720) (d:=1)
    (fun r hr hd => (hf r).trans (Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit12 (by norm_num)))
    (by norm_num) (by norm_num) (by linarith only [full_ge_split hu hu' i])
    (by linarith only [full_ge_split hu hu' i])
  have hh (r : ℕ) (hr : r ∈ S) : f r ≤ Twelve.table C (full (shifted u i)) r := by
    have hlow : ∀ s ∈ S, exp u < (s:ℝ) := fun s h =>
      (lt_log_iff_exp_lt (by exact_mod_cast (hs s h).1.pos)).mp (hs s h).2
    unfold C f Twelve.row
    rw [←Twelve.table_scale hn hq (hs r hr).1]
    exact shifted_general (lt_of_lt_of_le (by linarith) (shifted_lo i (by linarith))) hθ ha (scale_pos hn hq (hs r hr).1) S hlow
  apply (Twelve.finish h13 hh).trans_eq
  unfold C b u priceAt_split
  ring
end ChenTent.Late.Core.Chord
namespace SpectralChen
namespace Intervals.Rows.Ordered
namespace Shift
open Real SmoothingLimit
set_option maxHeartbeats 5000000 in
private lemma span_mid34 {r : ℝ} (hr : 4.4 ≤ r) (ht : r ≤ 193) :
    0.058*r ≤ 0.271 + r^2*(0.068*(20/(20^2+r^2))) +
      r^2*(0.110*(128/(128^2+r^2))) := by
  have h₀ : 0 < 20^2+r^2 := by positivity
  have h₁ : 0 < 128^2+r^2 := by positivity
  let P : ℝ := (2710-580*r)*(20^2+r^2)*(128^2+r^2) +
    680*20*r^2*(128^2+r^2)+1100*128*r^2*(20^2+r^2)
  have hp : 0 ≤ P := by
    rcases le_total r 16 with h|h
    · have hl : 0 ≤ r-4 := by linarith only [hr]
      have hu : 0 ≤ 16-r := by linarith only [h]
      have hi : P*(16-4)^5 =
          7166540800*(r-4)^0*(16-r)^5 +
          16250378240*(r-4)^1*(16-r)^4 +
          25379238400*(r-4)^2*(16-r)^3 +
          37662676480*(r-4)^3*(16-r)^2 +
          31373742080*(r-4)^4*(16-r)^1 +
          9862144000*(r-4)^5*(16-r)^0 := by unfold P; ring
      apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < (16-4)^5)
      rw [hi]
      positivity
    · have hl : 0 ≤ r-16 := by linarith only [h]
      have hu : 0 ≤ 193-r := by linarith only [ht]
      have hi : P*(193-16)^5 =
          9862144000*(r-16)^0*(193-r)^5 +
          313881144320*(r-16)^1*(193-r)^4 +
          3504217183840*(r-16)^2*(193-r)^3 +
          2270673201760*(r-16)^3*(193-r)^2 +
          103897464650390*(r-16)^4*(193-r)^1 +
          4065558931090*(r-16)^5*(193-r)^0 := by unfold P; ring
      apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < (193-16)^5)
      rw [hi]
      positivity
  unfold P at hp
  field_simp
  linarith only [hp]
set_option maxHeartbeats 5000000 in
theorem tent34_bound {r w : ℝ} (hr : 0 ≤ r) (h₀ : w ≤ 0.554)
    (h₁ : r*w ≤ 0.058) (h₂ : r^2*w ≤ 11.14) :
    w ≤ 0.398*(0.7/(0.7^2+r^2)) + 0.068*(20/(20^2+r^2)) + 0.110*(128/(128^2+r^2)) := by
  rw [← mul_div_assoc]
  have hs : 0 < 0.7^2+r^2 := by positivity
  have hl : 0 < 20^2+r^2 := by positivity
  have hu : 0 < 128^2+r^2 := by positivity
  by_cases h : r ≤ 4.4
  · refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ((le_div_iff₀ hs).mpr ?_) (by positivity)) (by positivity)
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
  rw [mul_add,mul_add]
  rcases le_total r 193 with he|he
  · exact (show r^2*w ≤ 0.058*r by nlinarith only [mul_le_mul_of_nonneg_right h₁ hr]).trans
      ((span_mid34 (by linarith only [h]) he).trans (add_le_add (add_le_add h₃ le_rfl) le_rfl))
  have hv : 1.34 ≤ r^2*(0.068*(20/(20^2+r^2))) := by
    field_simp
    nlinarith
  have hz : 9.74 ≤ r^2*(0.110*(128/(128^2+r^2))) := by
    field_simp
    nlinarith
  linarith only [h₂,h₃,hv,hz]
set_option maxHeartbeats 5000000 in
theorem tent34_domination {u A B v : ℝ} (hu : 34.5 ≤ u) (hA : A-u = 1/96)
    (hAB : A ≤ B) (hB : v-B = 1/96) (hv : v ≤ 1.74*u) (τ : ℝ)
    {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖smoothlimit_laplace (smoothlimit_window u A B v τ) ρ‖ ≤
      0.398*K 0.7 τ ρ + 0.068*K 20 τ ρ + 0.110*K 128 τ ρ := by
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
  have hb : 2/u ≤ 0.058 := (div_le_iff₀ hu0).mpr (by linarith)
  have hc : (2/(1/96)+2/(1/96))/u+5/u^2 ≤ 11.14 := by
    field_simp
    nlinarith
  simpa only [K,sq_abs] using tent34_bound (abs_nonneg _) (h₀.trans ha) (h₁.trans hb) (h₂.trans hc)
end Shift
section
open Finset Real SmoothingLimit SpectralChen.Intervals.Fourier
namespace Shift
set_option maxHeartbeats 5000000 in
theorem tent34_critical {u A B v : ℝ} (hu : 34.5 ≤ u) (hA : A-u = 1/96)
    (hAB : A ≤ B) (hB : v-B = 1/96) (hv : v ≤ 1.74*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖∑' ρ, GoldbachR581.dirichletCriticalZeroTerm χ
      (smoothlimit_laplace (smoothlimit_window u A B v τ)) ρ‖ ≤
      0.288*log ((q:ℝ)*(4+|τ|)) + 1.68 := by
  classical
  let W := smoothlimit_laplace (smoothlimit_window u A B v τ)
  have h₁ := (density_sum hp (by norm_num : (0:ℝ)<0.7) τ).mul_left 0.398
  have h₂ := (density_sum hp (by norm_num : (0:ℝ)<20) τ).mul_left 0.068
  have h₃ := (density_sum hp (by norm_num : (0:ℝ)<128) τ).mul_left 0.110
  have hm (z : ℂ) : ‖GoldbachR581.dirichletCriticalZeroTerm χ W z‖ ≤
      0.398*density χ (0.7) τ z + 0.068*density χ 20 τ z + 0.110*density χ 128 τ z := by
    rw [← smoothlimit_gm_term_eq,norm_mul,density,density,density,mul_left_comm (0.398:ℝ),
      mul_left_comm (0.068:ℝ),mul_left_comm (0.110:ℝ),← mul_add,← mul_add]
    by_cases hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · exact mul_le_mul_of_nonneg_left
        (tent34_domination hu hA hAB hB hv τ (smoothlimit_gm_line grh hp hz)) (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm ((h₁.add h₂).add h₃)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm ((h₁.add h₂).add h₃)).trans ?_)
  rw [(h₁.add h₂).tsum_add h₃,h₁.tsum_add h₂,tsum_mul_left,tsum_mul_left,tsum_mul_left]
  exact tent35_mass_pair hq hp grh τ
set_option maxHeartbeats 5000000 in
theorem tent34_window {u A B v : ℝ} (hu : 34.5 ≤ u) (hA : A-u = 1/96)
    (hAB : A ≤ B) (hB : v-B = 1/96) (hv : v ≤ 1.74*u) (τ : ℝ)
    {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (grh : smoothlimit_grh) (hp : χ.IsPrimitive) :
    ‖smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (smoothlimit_window u A B v τ)‖ ≤
      0.288*log ((q:ℝ)*(4+|τ|)) + 1.682 := by
  have hu0 : 0 < u := by linarith
  have huA : u < A := by linarith
  have hBv : B < v := by linarith
  rw [smoothlimit_gm_window_formula grh hp hu0 huA hAB hBv τ,ite_eq_right hq,zero_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  exact (add_le_add (Middle.trivial_bound (by linarith) huA hAB hBv (by linarith) τ χ)
    (tent34_critical hu hA hAB hB hv τ hq grh hp)).trans_eq (by ring)
end Shift
namespace Cell
variable (c : Cell)
set_option maxHeartbeats 5000000 in
theorem tent34_T5_strong (grh : smoothlimit_grh) (hh : c.h = 1/96) (hu : 34.5 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo) (d : ℕ) :
    c.T5 d 0.288 2.17 := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have : NeZero f := ⟨(Nat.pos_of_mem_divisors hf).ne'⟩
  have hb := Shift.tent34_window hu (show c.Y-c.lo = 1/96 by unfold lo; linarith) h
    (show c.hi-c.U = 1/96 by unfold hi; linarith) hv τ hf' (χ := χ) grh
    (mem_filter.mp hχ).2
  have he := c.tent33_power (by linarith only [hu]) h hv χ τ
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hb).trans (by linarith))
theorem tent34_T5 (grh : smoothlimit_grh) (hh : c.h = 1/96) (hu : 34.5 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo) (d : ℕ) :
    c.T5 d 0.288 2.17 :=
  c.tent34_T5_strong grh hh hu h hv d
end Cell
end
end Intervals.Rows.Ordered
namespace Resolvent.Finite.Central3
open Lanes Real SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
variable {z : OpeningGroup} {P J : List ℕ} {N : ℕ} {t key ξ C M : ℝ} {c : Cell}
set_option maxHeartbeats 5000000 in
theorem Plan.narrow34 {H S G m : ℝ} (g : GRH) (grh : smoothlimit_grh)
    (hL : 42 ≤ log N) (hH : c.b ≤ H) (hw : log N ≤ c.b) (ht : t ≤ log N/2)
    (hD : 2 ≤ exp ξ) (hY : ξ ≤ c.Y-c.h)
    (hr : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hs : Fourier.mass (c.short N) ≤ S)
    (hh : c.h = 1/96) (hu : 34.5 ≤ c.lo) (hy : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo)
    (hwide : 28.75 ≤ c.b-2*c.Y) (hZ : 6.25 ≤ c.Z)
    (hg : G ≤ t-c.b+2*c.Y+3.21875) (hm : 0 < m) (hM : m ≤ M) :
    Plan c N P ξ t H S G m M := by
  refine ⟨hL,hH,hw,ht,hD,hY,hr,hs,c.tent34_T5 grh hh hu hy hv,?_,hm,hM,?_,
    spaced_spacing g hwide hZ N⟩
  · simp only [spacedCell]
    linarith only [hg]
  · unfold Cell.z
    linarith only [hZ,add_one_le_exp c.Z]
end Resolvent.Finite.Central3
end SpectralChen
namespace ChenTent
namespace Split12
open ChenTent.Medium (num edge start finish)
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s H P : ℕ} {L : ℝ}
section
def est (i : ℕ) := logval 1000 (2000-num i) + up D 5000000
def steps (i : ℕ) := min 33000 (1000000*D / ((2000-num i)*est i))
def lift (i : ℕ) := up 833764000 (ChenTent.Late.Core.Chord.span i)
def coeff (H i : ℕ) := H*1000120 + lift i - 720*steps i
def bare (i : ℕ) := up (est i*3000) (3000-num (i+1))
def raw (H i : ℕ) := coeff H i * bare i
def cost (H i : ℕ) := raw H i * logval (num i) (num (i+1))
def rate (H i : ℕ) : ℝ := raw H i / ((H:ℝ)*1000000*D)
def charge (H i : ℕ) : ℝ := cost H i / ((H:ℝ)*1000000*D^2)
def unit (L : ℝ) (q : ℕ) :=
  (log ((B L q - L/3)/(L/3)) + 1/5000000) * L / B L q / q
def fits (H P : ℕ) : Bool :=
  (List.range 733).all (fun i => decide
    (1000 ≤ steps i ∧ steps i ≤ 33000 ∧ steps i*((2000-num i)*est i) ≤ 1000000*D ∧
     720*steps i ≤ H*1000120 + lift i ∧ raw H (i+1) ≤ raw H i)) &&
    decide (((List.range 733).map (cost H)).sum + raw H 0 * up D 500 ≤ P*H*D^2)
def t (_H : ℕ) := 35
def fullPrice (_H : ℕ) := 544247
def rebate (H j : ℕ) :=
  ((List.range j).map (cost (t H))).sum / (t H*D^2)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem fit_at (H : ℕ) : fits (t H) (fullPrice H) = true := by
  change fits 35 544247 = true
  decide +kernel
theorem t_pos (H : ℕ) : 0 < t H := by unfold t; decide
end
section
lemma valid (hf : fits H P = true) (hi : i < 733) :
    1000 ≤ steps i ∧ steps i ≤ 33000 ∧ steps i*((2000-num i)*est i) ≤ 1000000*D ∧
    720*steps i ≤ H*1000120 + lift i ∧ raw H (i+1) ≤ raw H i := by
  simp only [fits,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hf
  exact hf.1 i hi
lemma rate_pos (H i : ℕ) : 0 ≤ rate H i := by unfold rate; positivity
lemma rates (hf : fits H P = true) (hi : i < 733) : rate H (i+1) ≤ rate H i :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (valid hf hi).2.2.2.2) (by positivity)
lemma raw_init (H : ℕ) : rate H 0 * 0.002 ≤
    ((raw H 0 * up D 500 : ℕ):ℝ) / ((H:ℝ)*1000000*D^2) := by
  have hu := up_bound (a:=D) (b:=500) (by norm_num)
  have hp : 0.002 ≤ (up D 500:ℝ)/D := by
    rw [le_div_iff₀ D_pos]
    push_cast at hu
    linarith only [hu]
  refine (mul_le_mul_of_nonneg_left hp (rate_pos H 0)).trans_eq ?_
  rw [rate,div_mul_div_comm,Nat.cast_mul,pow_two,mul_assoc ((H:ℝ)*1000000)]
lemma price (hf : fits H P = true) (hh : 0 < H) :
    rate H 0 * 0.002 + ∑ i ∈ range 733, charge H i ≤ (P:ℝ)/1000000 := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at hf
  have hs := hf.2
  have he : ∑ i ∈ range 733, charge H i =
      (((List.range 733).map (cost H)).sum:ℝ) / ((H:ℝ)*1000000*D^2) :=
    Medium.eq_cost_any (cost H) _ _
  rw [he, add_comm]
  apply le_trans (add_le_add le_rfl (raw_init H))
  rw [←add_div,←Nat.cast_add]
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))
  push_cast
  have h := D_pos
  exact le_of_eq (by field_simp)
theorem inc (i : ℕ) (hL : 99 ≤ L) : edge L i ≤ edge L (i+1) := by
  have h0 : 0 < L := by linarith
  unfold edge
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by unfold num; omega)) h0.le) (by norm_num)
end
section
open ChenTent.Late.Core.Chord (priceAt_split span_low shifted full)
def saving (i : ℕ) := (steps i:ℝ)/1000
set_option maxHeartbeats 5000000 in
lemma fee (hf : fits H P = true) (hi : i < 733) {u : ℝ}
    (hu : 33 ≤ u) (hmax : u ≤ H) :
    0 ≤ saving i ∧ saving i ≤ 33 ∧ priceAt_split u (saving i) i ≤ (coeff H i:ℝ)/(H*1000000) := by
  obtain ⟨h₁,h₂,_,h₃,_⟩ := valid hf hi
  have ht : (1000:ℝ) ≤ steps i := by exact_mod_cast h₁
  have ht' : (steps i:ℝ) ≤ 33000 := by exact_mod_cast h₂
  have h : 0 < (H:ℝ) := by linarith
  have h' : 0 < u := by linarith
  have hs := span_low i
  have hs' : 0 < (ChenTent.Late.Core.Chord.span i:ℝ) := by linarith
  let V := (ChenTent.Late.Core.Chord.span i:ℝ)
  let C := (833.764:ℝ)/V
  have hc : C ≤ 0.416882 := (div_le_iff₀ hs').mpr (by linarith only [hs])
  have hd : C ≤ (lift i:ℝ)/1000000 := by
    have hx := up_bound (a:=833764000) (b:=ChenTent.Late.Core.Chord.span i) hs'
    rw [div_le_iff₀ hs'] at hx
    change (833764000:ℕ) ≤ (lift i:ℝ) * V at hx
    push_cast at hx
    unfold C
    rw [div_le_div_iff₀ hs' (by norm_num)]
    linarith only [hx]
  unfold saving
  refine ⟨by positivity,by linarith,?_⟩
  rw [coeff,Nat.cast_sub h₃]
  push_cast
  have he : priceAt_split u ((steps i:ℝ)/1000) i =
      1.00012 + (C - 0.720*((steps i:ℝ)/1000))/u := by
    unfold C V priceAt_split full shifted
    field_simp
    ring
  rw [he]
  apply le_trans (b:=1.00012 + (C - 0.720*((steps i:ℝ)/1000))/H)
  · apply add_le_add le_rfl
    rw [div_le_div_iff₀ h' h]
    exact mul_le_mul_of_nonpos_left hmax (by linarith only [ht,hc])
  rw [le_div_iff₀ (by positivity)]
  have hpos : (H:ℝ) ≠ 0 := h.ne'
  rw [←mul_assoc,add_mul,div_mul_cancel₀ _ hpos]
  linarith only [hd]
set_option maxHeartbeats 5000000 in
lemma cap (hf : fits H P = true) (hi : i < 733) {x : ℝ} (hx : 0 < x)
    (ht : x ≤ (↑(2000-num i:ℕ):ℝ)/1000) (he : log x+1/5000000 ≤ (est i:ℝ)/D) :
    saving i * x * (log x + 1/5000000) ≤ 1 := by
  have h : (steps i:ℝ) * ((↑(2000-num i:ℕ):ℝ)*est i) ≤ 1000000*D := by
    exact_mod_cast (valid hf hi).2.2.1
  unfold saving
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (show (0:ℝ) ≤ (steps i:ℝ)/1000 by positivity)) (show (0:ℝ) ≤ (est i:ℝ)/D by positivity))
  have hp := D_pos
  field_simp
  linarith only [h]
set_option maxHeartbeats 5000000 in
lemma box (hf : fits H P = true) (ha : 33 ≤ L/3) (hmax : L/3 ≤ H) (hi : i < 733)
    (hl : edge L i < log q) (hu : log q ≤ edge L (i+1)) :
    saving i*((B L q-L/3)/(L/3))*(log ((B L q-L/3)/(L/3))+1/5000000) ≤ 1 ∧
    priceAt_split (L/3) (saving i) i * unit L q ≤ rate H i * (1/(q:ℝ)) := by
  have hn : num i ≤ 999 := by unfold num; omega
  have hn' : num (i+1) ≤ 1000 := by unfold num; omega
  have h0 : 0 < L := by linarith
  have h₁ : 0 < L/3 := by linarith
  have hx : (num (i+1):ℝ) ≤ 1000 := by exact_mod_cast hn'
  have hq : log q ≤ L/3 := by
    unfold edge at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hx h0.le]
  have hb : 0 < B L q := by unfold B; linarith
  have ht : (B L q - L/3)/(L/3) ≤ (↑(2000-num i:ℕ):ℝ)/1000 := by
    rw [Nat.cast_sub (show num i ≤ 2000 by omega),Nat.cast_ofNat,div_le_div_iff₀ h₁ (by norm_num)]
    unfold B
    unfold edge at hl
    linarith only [hl]
  have hp : 0 < (B L q - L/3)/(L/3) := div_pos (by unfold B; linarith) h₁
  have hg : log ((B L q - L/3)/(L/3)) ≤ (logval 1000 (2000-num i):ℝ)/D := by
    apply (log_le_log hp ht).trans
    simpa using logval_bound (a:=1000) (b:=2000-num i) (by decide) (by omega)
  have hd : (1:ℝ)/5000000 ≤ (up D 5000000:ℝ)/D := by
    rw [div_le_div_iff₀ (by norm_num) D_pos,one_mul,mul_comm]
    have hh := up_bound (a:=D) (b:=5000000) (by norm_num)
    rw [div_le_iff₀ (by norm_num)] at hh
    simpa [mul_comm] using hh
  have he : log ((B L q - L/3)/(L/3)) + 1/5000000 ≤ (est i:ℝ)/D := by
    rw [est,Nat.cast_add,add_div]
    exact add_le_add hg hd
  refine ⟨cap hf hi hp ht he, ?_⟩
  have hv := up_bound (a:=(logval 1000 (2000-num i)+up D 5000000)*3000)
    (b:=3000-num (i+1)) (by exact_mod_cast (show 0 < 3000-num (i+1) by omega))
  change _ ≤ (bare i : ℝ) at hv
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < 3000-num (i+1) by omega))] at hv
  push_cast [Nat.cast_sub (show num (i+1) ≤ 3000 by omega)] at hv
  have hr : (log ((B L q - L/3)/(L/3)) + 1/5000000) * 3000 ≤
      ((bare i:ℝ)/D) * (3000 - num (i+1)) := by
    refine (mul_le_mul_of_nonneg_right (add_le_add hg hd)
      (by norm_num : (0:ℝ) ≤ 3000)).trans ?_
    rw [←add_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hv D_pos.le
  have h₂ : L * (3000 - num (i+1)) ≤ 3000 * B L q := by
    unfold edge at hu
    unfold B
    linarith only [hu]
  have h₃ : 0 ≤ (bare i:ℝ)/D := by positivity
  have hw : unit L q ≤ (bare i:ℝ)/D * (1/(q:ℝ)) := by
    unfold unit
    rw [←div_eq_mul_one_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left hr h0.le,mul_le_mul_of_nonneg_left h₂ h₃]
  have hunit : 0 ≤ unit L q := by
    have hh : 1 ≤ (B L q - L/3)/(L/3) := (one_le_div h₁).mpr (by unfold B; linarith)
    have := log_nonneg hh
    unfold unit
    positivity
  refine (mul_le_mul_of_nonneg_right (fee hf hi ha hmax).2.2 hunit).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [←mul_assoc,div_mul_div_comm,rate,raw,Nat.cast_mul]
end
end Split12
namespace Late.EdgeSplit
open ChenTent.Split12 (unit)
open ChenTent.Late.Core (A)
open ChenTent.Late.Core.Chord (row_cut_split priceAt_split)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
set_option maxHeartbeats 5000000 in
theorem per_prime (g : GRH) (hn : 0 < N) (hL : 99 ≤ log N) (hU : log N ≤ 114)
    (hq : q.Prime) (hl : log q ≤ log N/3) (i : ℕ) (hgrid : log q ≤ ChenTent.Medium.edge (log N) (i+1))
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 33)
    (hc : k*((B (log N) q-A (log N))/A (log N))*
      (log ((B (log N) q-A (log N))/A (log N))+1/5000000) ≤ 1) (d : Cell)
    (hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p) :
    log N / 4 * longMass d N q ≤
      (N:ℝ)/12 * (priceAt_split (A (log N)) k i * unit (log N) q) := by
  have hb : 0 < B (log N) q := by unfold B; linarith
  have hu : 33 ≤ A (log N) := by unfold A; linarith only [hL]
  have ha : 0 < A (log N) := by linarith only [hu]
  have hs₀ : ∀ p ∈ d.long, A (log N) ≤ log p := fun p hp => (hs p hp).2.le
  have he : B (log N) q * longMass d N q ≤
      2 * ∑ r ∈ d.long, ∑ s ∈ d.long, Core.Chord.test (Core.Chord.shifted (A (log N)) i) (alpha N) (scale N q r) s := by
    unfold longMass
    simp only [mul_sum]
    have h := sum_le_sum (s := d.long) fun r hr => sum_le_sum (s := d.long) fun s h =>
      Core.Chord.symmetric_bound d (band (Core.Chord.large_nat_edge (N:=N) (by linarith only [hL]))) hn hq hb.le ha (Core.Chord.shifted_lo i ha) (Core.Chord.shifted_hi hL i q hgrid) (hs r hr).1 (hs s h).1 (hs₀ r hr) (hs₀ s h)
    simp only [sum_add_distrib] at h
    have ht : (∑ r ∈ d.long, ∑ s ∈ d.long, Core.Chord.test (Core.Chord.shifted (A (log N)) i) (alpha N) (scale N q s) r) =
        ∑ r ∈ d.long, ∑ s ∈ d.long, Core.Chord.test (Core.Chord.shifted (A (log N)) i) (alpha N) (scale N q r) s := sum_comm
    rw [ht,← two_mul] at h
    simpa only [mul_sum] using h
  have hrow := row_cut_split i (E:=1/5000000) (Edge99.theta_uniform g (by linarith only [hu]))
    (by norm_num) (fun hh s hp => S09.t2_edge33 g hu hh s hp) hn
    (by linarith only [hL]) hU hq hl hk hk' hc d.long hs
  have h₁ := he.trans (mul_le_mul_of_nonneg_left hrow (by norm_num))
  apply le_of_mul_le_mul_left _ hb
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ log N / 4 by linarith)
  unfold unit
  unfold A at h₂ ⊢
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq.pos
  field_simp at h₂ ⊢
  linarith only [h₂]
end Late.EdgeSplit
namespace Split12
open ChenTent.Medium (num edge start finish)
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s H P : ℕ} {L : ℝ}
section
def under (L : ℝ) (S : Finset ℕ) (i : ℕ) := S.filter fun p : ℕ => log p ≤ edge L i
def mass (L : ℝ) (S : Finset ℕ) (i : ℕ) := ∑ p ∈ under L S i, 1/(p:ℝ)
def target (w : ℕ → ℝ) (L : ℝ) (S : Finset ℕ) (i : ℕ) := ∑ p ∈ under L S i, w p
variable {S : Finset ℕ}
variable {w : ℕ → ℝ}
def Local (L : ℝ) (S : Finset ℕ) (w : ℕ → ℝ) (H : ℕ) : Prop :=
  ∀ q ∈ S, ∀ i < 733, edge L i < log q → log q ≤ edge L (i+1) →
    w q ≤ rate H i * (1/(q:ℝ))
lemma box_sum (hw : Local L S w H) (hL : 99 ≤ L) (hi : i < 733) :
    target w L S (i+1) - target w L S i ≤ rate H i * (mass L S (i+1) - mass L S i) := by
  simp only [target, mass, under, sum_filter, ← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro q hmem
  by_cases hq : log q ≤ edge L i
  · simp [hq,hq.trans (inc _ hL)]
  by_cases hq' : log q ≤ edge L (i+1)
  · simpa [hq,hq'] using hw q hmem i hi (lt_of_not_ge hq) hq'
  simp [hq,hq']
end
section
variable {S : Finset ℕ} {w : ℕ → ℝ}
def room (L : ℝ) (S : Finset ℕ) (j i : ℕ) :=
  log (edge L i / edge L j) + 0.002 - mass L S i
set_option maxHeartbeats 5000000 in
theorem delta (H : ℕ) (hL : 99 ≤ L) (i : ℕ) :
    rate H i * (log (edge L (i+1)/edge L j) - log (edge L i/edge L j)) ≤ charge H i := by
  have h0 : 0 < L := by linarith
  have h₄ : 0 < edge L j := by unfold edge num; positivity
  have h₁ : 0 < edge L i := by unfold edge num; positivity
  have h₂ : 0 < edge L (i+1) := by unfold edge num; positivity
  have h₃ : 0 < (num i:ℝ) := by unfold num; positivity
  rw [←log_div (by positivity) (by positivity),div_div_div_cancel_right₀ (by positivity)]
  have he : edge L (i+1)/edge L i = (num (i+1):ℝ)/num i := by
    unfold edge
    field_simp
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left
    (logval_bound (by unfold num; omega) (by unfold num; omega)) (rate_pos H i))
  rw [rate,div_mul_div_comm,charge,cost,Nat.cast_mul,pow_two,mul_assoc ((H:ℝ)*1000000)]
theorem rates_le (hf : fits H P = true) (hj : j ≤ 733) : rate H j ≤ rate H 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (rates hf hj).trans (ih (by omega))
def extraFar (i : ℕ) : ℝ := if 224 ≤ i then 0.000735 else 0
variable {x u : ℝ}
def part (x : ℝ) (k : ℕ) := min x ((↑(k-15:ℕ):ℝ)*0.0033)
lemma part_le (x : ℝ) (i : ℕ) : part x i ≤ x := min_le_left _ _
lemma part_mono (x : ℝ) (i : ℕ) : part x i ≤ part x (i+1) :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num))
lemma part_full (hx : x ≤ 0.0095) (hk : 18 ≤ i) : part x i = x := by
  have h : (3:ℝ) ≤ ↑(i-15:ℕ) := by exact_mod_cast (show 3 ≤ i-15 by omega)
  exact min_eq_left (by linarith)
lemma part_step (hf : fits H P = true) (hx : x ≤ 0.0095) (k : ℕ) (hk : 15 ≤ k) :
    rate H 17 * (part x (k+1)-part x k) ≤ rate H k * (part x (k+1)-part x k) := by
  rcases le_or_gt k 17 with h|h
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (part_mono x k))
    have h₁ : rate H 16 ≤ rate H 15 := rates hf (by decide : 15 < 733)
    have h₂ : rate H 17 ≤ rate H 16 := rates hf (by decide : 16 < 733)
    interval_cases k <;> linarith only [h₁,h₂]
  · rw [part_full hx (by omega : 18 ≤ k+1),part_full hx h,sub_self,mul_zero,mul_zero]
private lemma lower_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : x*b ≤ b-a) :
    x ≤ log (b/a) := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  rw [log_div hb.ne' ha.ne']
  have h' : a/b ≤ 1-x := (div_le_iff₀ hb).mpr (by linarith only [he])
  linarith only [h,h']
set_option maxHeartbeats 5000000 in
lemma exact_room (g : GRH) (hL : 104 ≤ L) (hu : 9.875 ≤ u)
    (hx : x ≤ 0.0095) (he : x*u ≤ u-edge L 15)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p)
    (i : ℕ) (hi : 16 ≤ i) : 0 ≤ room L S 15 i - part x i - extraFar i := by
  have h₀ : 0 < L := by linarith
  have hu' : 0 < u := by linarith
  have hj : 0 < edge L 15 := by unfold edge num; positivity
  have hv : 0 < edge L i := by unfold edge num; positivity
  have hm : Monotone (edge L) := monotone_nat_of_le_succ (fun k => inc k (by linarith))
  by_cases ha : u ≤ edge L i
  · have hp (p : ℕ) (h : p ∈ under L S i) :
        Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp (edge L i) := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      obtain ⟨hpr,hp'⟩ := hs p h₁
      have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      exact ⟨hpr,(le_log_iff_exp_le h₁).mp hp'.le,(log_le_iff_le_exp h₁).mp h₂⟩
    have hb : mass L S i ≤ log (edge L i/u) + 0.002 - extraFar i := by
      unfold extraFar mass
      split_ifs with hf
      · have h17 : 17 ≤ edge L i := by
          apply le_trans _ (hm hf)
          norm_num [edge,num]
          linarith
        have hh := SignedReflection.Reciprocal.S09.t2_grid_far g hu ha h17 (under L S i) hp
        linarith only [hh]
      · rw [sub_zero]
        exact SignedReflection.Reciprocal.S09.t2_grid g hu ha (under L S i) hp
    have hh := lower_log hj hu' he
    rw [log_div hv.ne' hu'.ne'] at hb
    rw [log_div hu'.ne' hj.ne'] at hh
    unfold room
    rw [log_div hv.ne' hj.ne']
    linarith only [hh,hb,part_le x i]
  · have hem : under L S i = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp hh
      exact ha ((hs p hp).2.le.trans hh)
    have hb : part x i ≤ log (edge L i / edge L 15) := by
      apply lower_log hj hv
      rcases le_or_gt 18 i with h|h
      · have hh : edge L 18 ≤ edge L i := hm h
        rw [part_full hx h]
        have hg := mul_le_mul_of_nonneg_right hx hv.le
        norm_num [edge,num] at hh
        unfold edge num at hg ⊢
        push_cast at hg ⊢
        linarith only [hg,hh,h₀]
      · have hp := mul_le_mul_of_nonneg_right
          (min_le_right x ((↑(i-15:ℕ):ℝ)*0.0033)) hv.le
        interval_cases i <;> norm_num [edge,num,part] at hp ⊢ <;> linarith only [hp,h₀]
    have hf : extraFar i ≤ 0.000735 := by unfold extraFar; split <;> norm_num
    unfold room mass
    rw [hem,sum_empty]
    linarith only [hb,hf]
set_option maxHeartbeats 5000000 in
lemma exact_step (hx₀ : 0 ≤ x) (hw : Local L S w H) (hf : fits H P = true) (g : GRH)
    (hL : 104 ≤ L) (hu : 9.875 ≤ u) (hx : x ≤ 0.0095) (he : x*u ≤ u-edge L 15)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p) (he' : edge L 15 ≤ u)
    (k : ℕ) (ha : 15 ≤ k) (hk : k ≤ 733) :
    target w L S k + rate H k * (room L S 15 k - part x k - extraFar k)
      + rate H 17*part x k + rate H 223*extraFar k + ∑ i ∈ range 15, charge H i ≤
      rate H 0 * 0.002 + ∑ i ∈ range k, charge H i := by
  induction k, ha using Nat.le_induction with
  | base =>
    have hem : under L S 15 = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp hh
      exact (he'.trans_lt (hs p hp).2).not_ge hh
    have h₀ : 0 < L := by linarith
    have hh : edge L 15 ≠ 0 := by unfold edge num; positivity
    have hf₀ : extraFar 15 = 0 := by norm_num [extraFar]
    have hx₁ : part x 15 = 0 := by simp [part,hx₀]
    simp only [hx₁,target,room,mass,hem,sum_empty,div_self hh,log_one,zero_add,sub_zero,hf₀]
    linarith only [rates_le hf hk]
  | succ k ha ih =>
    have hi : k < 733 := hk
    have h₀ := mul_le_mul_of_nonneg_right (rates hf hi)
      (exact_room g hL hu hx he hs (k+1) (by omega))
    have add : rate H 223 * (extraFar (k+1)-extraFar k) =
        rate H k * (extraFar (k+1)-extraFar k) := by
      by_cases h : k = 223
      · rw [h]
      have heq : extraFar (k+1) = extraFar k := by
        unfold extraFar; split_ifs <;> first | rfl | omega
      rw [heq,sub_self,mul_zero,mul_zero]
    conv_rhs => rw [sum_range_succ]
    have h₁ := ih hi.le
    have h99 : 99 ≤ L := by linarith
    unfold room at h₁ h₀ ⊢
    linarith only [h₁,h₀,add,part_step hf hx k ha,box_sum hw h99 hi,delta (j:=15) H h99 k]
set_option maxHeartbeats 5000000 in
theorem exact_grid (hx₀ : 0 ≤ x) (hw : Local L S w (t H)) (g : GRH) (hL : 104 ≤ L)
    (hu : 9.875 ≤ u) (hx : x ≤ 0.0095) (he : x*u ≤ u-edge L 15)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p ∧ log p ≤ L/3) (he' : edge L 15 ≤ u) :
    ∑ q ∈ S, w q + rate (t H) 17*x + rate (t H) 223*0.000735 ≤
      ((fullPrice H:ℝ)-rebate H 15)/1000000 := by
  have hf := fit_at H
  have hh := t_pos H
  have hr : ∀ p ∈ S, Nat.Prime p ∧ u < log p := fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩
  have htt : under L S 733 = S := by
    rw [under,finish]
    exact filter_true_of_mem fun p hp => (hs p hp).2.2
  have hm := (exact_step hx₀ hw hf g hL hu hx he hr he' 733 (by decide) le_rfl).trans (price hf hh)
  have h := mul_nonneg (rate_pos (t H) 733) (exact_room g hL hu hx he hr 733 (by decide))
  have hreb : rebate H 15 * (t H*D^2) ≤ ((List.range 15).map (cost (t H))).sum :=
    Nat.div_mul_le_self _ _
  have hb : (rebate H 15:ℝ)/1000000 ≤ ∑ i ∈ range 15, charge (t H) i := by
    rw [show ∑ i ∈ range 15, charge (t H) i =
        (((List.range 15).map (cost (t H))).sum:ℝ) / ((t H:ℝ)*1000000*D^2) from
      Medium.eq_cost_any (cost (t H)) _ _]
    apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hreb) (by positivity))
    push_cast
    have hD := D_pos
    exact le_of_eq (by field_simp)
  rw [target,htt] at hm
  have ht : extraFar 733 = 0.000735 := by norm_num [extraFar]
  rw [ht,part_full hx (by decide : 18 ≤ 733)] at hm h
  linarith only [hm,h,hb]
end
end Split12
namespace Late.Edge104
open ChenTent.Split12
open ChenTent.Medium (edge)
open ChenTent.Late.Core (A)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s H j : ℕ}
open SignedReflection.Reciprocal.Window.Fast (D D_pos)
def credit (b : ℕ) : ℝ := (min b 9500:ℕ) / (1000000:ℝ)
def priceCode (b : ℕ) : ℕ := (255745 - 294*(min b 9500)/1000)/10
def feeAt (b : ℕ) : ℝ := priceCode b / 100000
lemma credit_nonneg (b : ℕ) : 0 ≤ credit b := by unfold credit; positivity
lemma credit_le (b : ℕ) : credit b ≤ 0.0095 := by
  have hh : (↑(min b 9500):ℝ) ≤ 9500 := by exact_mod_cast min_le_right b 9500
  unfold credit
  linarith only [hh]
lemma floor_code (b : ℕ) : 25295 ≤ priceCode b := by
  unfold priceCode
  omega
lemma feeAt_pos (b : ℕ) : 0.20 ≤ feeAt b := by
  have h : (25295:ℝ) ≤ priceCode b := by exact_mod_cast floor_code b
  unfold feeAt
  linarith only [h]
private lemma rate_ge (n d : ℕ) (h : d * (t 105 * 1000000 * Window.Fast.D) ≤ 1000*Split12.raw (t 105) n) :
    (d:ℝ)/1000 ≤ rate (t 105) n := by
  have ht : (0:ℝ) < t 105 := Nat.cast_pos.mpr (t_pos _)
  have hd := D_pos
  rw [rate,div_le_div_iff₀ (by norm_num) (by positivity),mul_comm (Split12.raw (t 105) n:ℝ)]
  exact_mod_cast h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem credit_bound (b : ℕ) :
    ((fullPrice 105:ℝ)-rebate 105 15)/1000000 -
      rate (t 105) 17*credit b - rate (t 105) 223*0.000735 ≤ 2*feeAt b := by
  have h₀ : fullPrice 105 = 544247 := by decide +kernel
  have h₁ : rebate 105 15 = 32423 := by decide +kernel
  have h₂ := rate_ge 17 588 (by decide +kernel)
  have h₃ := rate_ge 223 481 (by decide +kernel)
  have ha : 255736*1000 ≤ 10000*priceCode b + 294*(min b 9500) := by
    unfold priceCode
    omega
  have hb : (255736:ℝ)*1000 ≤ 10000*priceCode b + 294*(↑(min b 9500):ℝ) := by exact_mod_cast ha
  rw [h₀,h₁]
  have hc := mul_le_mul_of_nonneg_right h₂ (credit_nonneg b)
  unfold credit at hc ⊢
  unfold feeAt
  push_cast at *
  linarith only [h₃,hb,hc]
theorem exact_interval (d : Cell) (hb : d.b = log N)
    (hz : d.Z ≤ d.Z) (hy : log N/3 ≤ d.Y)
    (hq : q ∈ d.short N) :
    Nat.Prime q ∧ d.Z < log q ∧ log q ≤ log N/3 := by
  rw [short,Q] at hq
  obtain ⟨hr,hpr,hz',-⟩ := mem_filter.mp hq
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hpr.pos
  have hu := (log_le_iff_le_exp hq₀).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans
      (Nat.floor_le (exp_pos _).le))
  exact ⟨hpr,hz.trans_lt ((lt_log_iff_exp_lt hq₀).mpr hz'),by linarith only [hu,hb,hy]⟩
set_option maxHeartbeats 5000000 in
theorem edge_price (g : GRH) (h : 104 ≤ log N) (hh : log N ≤ 105)
    (d : Cell) (hb : d.b = log N) (hz₀ : 9.875 ≤ d.Z) (b : ℕ)
    (hz : credit b*d.Z ≤ d.Z-edge (log N) 15) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * feeAt b := by
  have hL : 99 ≤ log N := by linarith
  have hU : log N ≤ 114 := by linarith
  have hn : 0 < N := by have := Core.Chord.large_nat_edge (N:=N) hL; omega
  have hf := fit_at 105
  have hmax : log N/3 ≤ t 105 := by unfold t; push_cast; linarith only [hh]
  have hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p := by
    intro p hp
    obtain ⟨_,hpr,hlo,-⟩ := mem_filter.mp hp
    exact ⟨hpr,hy.trans_lt hlo⟩
  have hy' : log N/3 ≤ d.Y := by linarith only [hy,d.hpos]
  have hshort : ∀ q ∈ d.short N, Nat.Prime q ∧ d.Z < log q ∧ log q ≤ log N/3 :=
    fun _ hq => exact_interval d hb le_rfl hy' hq
  let w := fun q => log N / 4 * longMass d N q / ((N:ℝ)/12)
  have hN : (0:ℝ) < N := by positivity
  have hw : Local (log N) (d.short N) w (t 105) := by
    intro q hq i hi hlu hhu
    have ha : 33 ≤ log N / 3 := by linarith
    obtain ⟨hk,hk',-⟩ := fee hf hi ha hmax
    obtain ⟨hc,hw⟩ := box hf ha hmax hi hlu hhu
    unfold w
    rw [div_le_iff₀ (by positivity),mul_comm _ ((N:ℝ)/12)]
    exact (EdgeSplit.per_prime g hn hL hU (hshort q hq).1 (hshort q hq).2.2 i hhu hk hk' hc d hs).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have he : edge (log N) 15 ≤ d.Z := by
    linarith only [hz,mul_nonneg (credit_nonneg b) (by linarith only [hz₀] : 0 ≤ d.Z)]
  have hx := exact_grid (credit_nonneg b) hw g h hz₀ (credit_le b) hz hshort he
  have h₁ : ∑ q ∈ d.short N, w q ≤ 2*feeAt b := by linarith only [hx,credit_bound b]
  have he : d.tL N (fun _ => 1) = ∑ q ∈ d.short N, log N / 4 * longMass d N q := by
    rw [tL_eq,hb,mul_sum]
    simp only [longMass,Nat.cast_mul,mul_one]
  unfold w at h₁
  rw [←sum_div,div_le_iff₀ (by positivity),←he] at h₁
  linarith only [h₁]
end Late.Edge104
end ChenTent
namespace SignedReflection.Reciprocal.S09.FiveCell
namespace FiveCellExtend113
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨113,114,32,1825,1202100812537730,5859183115209017,5597,256,5136868199044128,113963299038⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate5 setup = true := by decide +kernel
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
def p160:CPX p:=by
 have h:=prep p128 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p181:CPX p:=by
 have h:=prep p160 21
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := refJob setup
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
def q391:CPX q:=by
 have h:=prep q384 7
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 9 14464 0x1242200120a20012422000a422001a0220012422000a0220012022000a0220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 334 544 true block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 334 544 true table = true :=
  b0.entire p181.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end FiveCellExtend113
namespace FiveCellExtend116
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨116,117,32,1873,1207910456057038,5859183115209017,5723,256,5136868199044128,89102082632⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate5 setup = true := by decide +kernel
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
def p160:CPX p:=by
 have h:=prep p128 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p189:CPX p:=by
 have h:=prep p160 29
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := refJob setup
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
def q391:CPX q:=by
 have h:=prep q384 7
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 12 14848 0xa0220012022000a4220012422000a0220012422000a422000a422000a0a2000a0220012422000a4220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 342 544 true block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 342 544 true table = true :=
  b0.entire p189.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end FiveCellExtend116
namespace FiveCellExtend112
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨112,113,32,1809,1202100812537730,5859183115209017,5554,256,5136868199044128,123947840167⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : certificate5 setup = true := by decide +kernel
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
def p160:CPX p:=by
 have h:=prep p128 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p178:CPX p:=by
 have h:=prep p160 18
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def q := refJob setup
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
def q391:CPX q:=by
 have h:=prep q384 7
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 12 14336 0x12422000a0220012022000a4220012422000a0220012022000a422000a422000a0a2000a022000a0220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 331 544 true block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 331 544 true table = true :=
  b0.entire p178.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end FiveCellExtend112
end SignedReflection.Reciprocal.S09.FiveCell
end
