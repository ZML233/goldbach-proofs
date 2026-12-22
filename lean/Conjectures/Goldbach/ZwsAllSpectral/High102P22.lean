import Conjectures.Goldbach.ZwsAllSpectral.High102P21
import Conjectures.Goldbach.ZwsAllSpectral.High102P19

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09.RootCell
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item reaches reaches_spec)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem claim_book {L R : ℕ} {b : Bool} {xs : List Item}
    (h : validBook z L R b xs = true) (he : Even N) (hreg : Adequate b N z)
    (hl : (z.lo:ℝ) ≤ log N) (hu : log N < (z.H:ℝ)) :
    claim b N := by
  simp only [validBook,Bool.and_eq_true] at h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h
  obtain ⟨⟨r,t⟩,hi,ha,hb⟩ := reaches_spec (x:=log N) h₂
    (by push_cast; linarith only [hl]) (by push_cast; linarith only [hu])
  obtain ⟨e,hf,c,d,hz,hy,hcost⟩ :=
    verified_inputs ChenTent.lines hreg h₁ (List.all_eq_true.mp h₃ (r,t) hi) ha hb
  have hn : 4 ≤ N := by have := ChenTent.Late.Core.Chord.large_nat_edge (N:=N) (by linarith only [d.large]); omega
  have hgrp : 106 ≤ ((normal z).H:ℝ) :=
    by exact_mod_cast (show 106 ≤ (normal z).H from hreg.2.2)
  obtain ⟨hp,hd⟩ := TFlex.ordinary_book_v2_99 (z:=normal z) ChenTent.lines he hn
    (factors h₁).1 e hgrp ha hb (height_lower z) hf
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
end SignedReflection.Reciprocal.S09.RootCell
namespace ChenTent.Late.Edge102
open ChenTent.Split12
open ChenTent.Medium (edge)
open ChenTent.Late.Core (A)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s H j : ℕ}
open SignedReflection.Reciprocal.Window.Fast (D D_pos)
def credit (b : ℕ) : ℝ := (min b 19800:ℕ) / (1000000:ℝ)
def priceCode (b : ℕ) : ℕ := (268675 - 296*(min b 19800)/1000)/10
def feeAt (b : ℕ) : ℝ := priceCode b / 100000
lemma credit_nonneg (b : ℕ) : 0 ≤ credit b := by unfold credit; positivity
lemma credit_le (b : ℕ) : credit b ≤ 0.0198 := by
  have hh : (↑(min b 19800):ℝ) ≤ 19800 := by exact_mod_cast min_le_right b 19800
  unfold credit
  linarith only [hh]
lemma floor_code (b : ℕ) : 26281 ≤ priceCode b := by
  unfold priceCode
  omega
lemma feeAt_pos (b : ℕ) : 0.20 ≤ feeAt b := by
  have h : (26281:ℝ) ≤ priceCode b := by exact_mod_cast floor_code b
  unfold feeAt
  linarith only [h]
private lemma rate_ge (n d : ℕ) (h : d * (t 104 * 1000000 * Window.Fast.D) ≤ 1000*Split12.raw (t 104) n) :
    (d:ℝ)/1000 ≤ rate (t 104) n := by
  have ht : (0:ℝ) < t 104 := Nat.cast_pos.mpr (t_pos _)
  have hd := D_pos
  rw [rate,div_le_div_iff₀ (by norm_num) (by positivity),mul_comm (Split12.raw (t 104) n:ℝ)]
  exact_mod_cast h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem credit_bound (b : ℕ) :
    ((fullPrice 104:ℝ)-rebate 104 3)/1000000 -
      rate (t 104) 8*credit b - rate (t 104) 232*0.000735 + (rate (t 104) 0 - rate (t 104) 23)*0.008 ≤ 2*feeAt b := by
  have h₀ : fullPrice 104 = 544247 := by decide +kernel
  have h₁ : rebate 104 3 = 6656 := by decide +kernel
  have h₂ := rate_ge 8 592 (by decide +kernel)
  have h₃ := rate_ge 232 475 (by decide +kernel)
  have h₄ : rate (t 104) 0 - rate (t 104) 23 ≤ 11/1000 := by
    have hd : 1000*Split12.raw (t 104) 0 ≤
        1000*Split12.raw (t 104) 23 + 11*(t 104 * 1000000 * Window.Fast.D) := by decide +kernel
    have hh : 1000*(Split12.raw (t 104) 0:ℝ) ≤
        1000*Split12.raw (t 104) 23 + 11*((t 104:ℝ) * 1000000 * Window.Fast.D) := by exact_mod_cast hd
    have ht : (0:ℝ) < t 104 := Nat.cast_pos.mpr (t_pos _)
    have hD := D_pos
    rw [rate,rate,←sub_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hh]
  have ha : 268666*1000 ≤ 10000*priceCode b + 296*(min b 19800) := by
    unfold priceCode
    omega
  have hb : (268666:ℝ)*1000 ≤ 10000*priceCode b + 296*(↑(min b 19800):ℝ) := by exact_mod_cast ha
  rw [h₀,h₁]
  have hc := mul_le_mul_of_nonneg_right h₂ (credit_nonneg b)
  unfold credit at hc ⊢
  unfold feeAt
  push_cast at *
  linarith only [h₃,h₄,hb,hc]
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
theorem edge_price (g : GRH) (h : 102 ≤ log N) (hh : log N ≤ 104)
    (d : Cell) (hb : d.b = log N) (hz₀ : d.Z = 9.375) (b : ℕ)
    (hz : credit b*d.Z ≤ d.Z-edge (log N) 3) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * feeAt b := by
  have hL : 99 ≤ log N := by linarith
  have hU : log N ≤ 114 := by linarith
  have hn : 0 < N := by have := Core.Chord.large_nat_edge (N:=N) hL; omega
  have hf := fit_at 104
  have hmax : log N/3 ≤ t 104 := by unfold t; push_cast; linarith only [hh]
  have hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p := by
    intro p hp
    obtain ⟨_,hpr,hlo,-⟩ := mem_filter.mp hp
    exact ⟨hpr,hy.trans_lt hlo⟩
  have hy' : log N/3 ≤ d.Y := by linarith only [hy,d.hpos]
  have hshort : ∀ q ∈ d.short N, Nat.Prime q ∧ d.Z < log q ∧ log q ≤ log N/3 :=
    fun _ hq => exact_interval d hb le_rfl hy' hq
  let w := fun q => log N / 4 * longMass d N q / ((N:ℝ)/12)
  have hN : (0:ℝ) < N := by positivity
  have hw : Local (log N) (d.short N) w (t 104) := by
    intro q hq i hi hlu hhu
    have ha : 33 ≤ log N / 3 := by linarith
    obtain ⟨hk,hk',-⟩ := fee hf hi ha hmax
    obtain ⟨hc,hw⟩ := box hf ha hmax hi hlu hhu
    unfold w
    rw [div_le_iff₀ (by positivity),mul_comm _ ((N:ℝ)/12)]
    exact (EdgeSplit.per_prime g hn hL hU (hshort q hq).1 (hshort q hq).2.2 i hhu hk hk' hc d hs).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have he : edge (log N) 3 ≤ d.Z := by
    linarith only [hz,mul_nonneg (credit_nonneg b) (by linarith only [hz₀] : 0 ≤ d.Z)]
  have hsit : S09.Gate.Site d.Z := by rw [hz₀]; exact S09.Gate.site300
  have hx := RiseGrid.exact_grid (credit_nonneg b) hw g h hsit (credit_le b) hz hshort he
  have h₁ : ∑ q ∈ d.short N, w q ≤ 2*feeAt b := by linarith only [hx,credit_bound b]
  have he : d.tL N (fun _ => 1) = ∑ q ∈ d.short N, log N / 4 * longMass d N q := by
    rw [tL_eq,hb,mul_sum]
    simp only [longMass,Nat.cast_mul,mul_one]
  unfold w at h₁
  rw [←sum_div,div_le_iff₀ (by positivity),←he] at h₁
  linarith only [h₁]
end ChenTent.Late.Edge102
namespace SignedReflection.Packets.FinitePrime
open SpectralChen.Intervals.Rows.Quadratic SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Intervals.Rows SpectralChen.Resolvent SpectralChen.SignedStep
open Real
variable {N q b : ℕ} {z : ℝ} {P J : List ℕ}
structure Base98 (N q b : ℕ) (z : ℝ) (P : List ℕ) : Prop where
  hn : 0 < N
  low : 42 ≤ log N
  nodup : (P ++ seven).Nodup
  cover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z
  positive : 0 < q
  unit : N.Coprime q
  rad : b ∣ q
  single : ∀ p, p.Prime → p ∣ q → p = b
  clear : ∀ p ∈ P ++ seven, q.Coprime p
theorem Base98.arith (B : Base98 N q b z P) (hj : J ⊆ P ++ seven) :
    (∀ p ∈ J, Nat.Prime p) ∧ q.Coprime J.prod :=
  ⟨fun p h => ((B.cover p).mp (hj h)).1,list_coprime (fun p h => B.clear p (hj h))⟩
theorem Base98.density (B : Base98 N q b z P) :
    1 ≤ V N z / v (P ++ seven) * (1:ℝ) := by
  have hv : prob N (P ++ seven) = V N z := by
    have h := reference_value (N:=N) (q:=1) B.nodup B.cover
    simpa [primeReference,prob] using h
  have hu := prob_range (N:=N) B.nodup (fun p hp => ((B.cover p).mp hp).2.1)
  rw [hv] at hu
  rw [mul_one]
  exact (one_le_div hu.2.2).mpr hu.1
end SignedReflection.Packets.FinitePrime
namespace SpectralChen.Resolvent.Finite.Central85
open SignedReflection.Reciprocal.S09
open Lanes (val positive val_mono)
def chkAux (r : Row) (z : OpeningGroup) :=
  decide (r.hi ≤ 128*z.H ∧ z.d = 256 ∧
    z.G + 2*r.hi ≤ r.lo+4*r.iy ∧ z.m ≤ r.m ∧ r.s ≤ z.W ∧
    85*128 ≤ r.lo ∧ r.hi ≤ 4600*128 ∧ 992 ≤ r.iz ∧ 1000*r.iz ≤ 105*r.lo ∧
    32*r.hi ≤ 100*r.iy ∧ 2*(r.iy+r.iz) ≤ r.lo ∧ 0 < z.m ∧ 0 < z.K ∧
    (r.lo*z.K/256)*256 = r.lo*z.K ∧
    (r.iy*z.K/128)*128 = r.iy*z.K ∧
    (r.iz*z.K/128)*128 = r.iz*z.K)
structure Entry (r : Row) (z : OpeningGroup) : Prop where
  hi : (r.hi:ℝ)/128 ≤ z.H
  gap : (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256 - (r.hi:ℝ)/128 + 2*((r.iy:ℝ)/128)
  lower : val z.m ≤ val r.m
  upper : val r.s ≤ val z.W
  low : 85 ≤ (r.lo:ℝ)/128
  max : (r.hi:ℝ)/128 ≤ 4600
  zmin : 7.75 ≤ (r.iz:ℝ)/128
  zmax : (r.iz:ℝ)/128 ≤ 0.105*((r.lo:ℝ)/128)
  ymin : 0.32*((r.hi:ℝ)/128) ≤ (r.iy:ℝ)/128
  sum : (r.iy:ℝ)/128+(r.iz:ℝ)/128 ≤ (r.lo:ℝ)/256
  hm : 0 < val z.m
  hk : 0 < z.K
  i_eq : (↑(r.lo*z.K/256:ℕ):ℝ)/z.K = (r.lo:ℝ)/256
  j_eq : (↑(r.iy*z.K/128:ℕ):ℝ)/z.K = (r.iy:ℝ)/128
  z_eq : (↑(r.iz*z.K/128:ℕ):ℝ)/z.K = (r.iz:ℝ)/128
set_option maxHeartbeats 5000000 in
theorem entry_of {r : Row} {z : OpeningGroup} (h : chkAux r z = true) : Entry r z := by
  unfold chkAux at h
  obtain ⟨hH,hd,hg,hm,hs,hl,hu,hz,hZ,hy,hY,h₀,hk,h₁,h₂,h₃⟩ := of_decide_eq_true h
  refine ⟨?_,?_,val_mono hm,val_mono hs,?_,?_,?_,?_,?_,?_,?_,hk,?_,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hH
  · rw [hd,Nat.cast_ofNat]
    have ht : (z.G:ℝ) + 2*r.hi ≤ r.lo + 4*(r.iy:ℝ) := by exact_mod_cast hg
    change (z.G:ℝ)/256 ≤ _
    linarith only [ht]
  · rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast hl
  · rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast hu
  · have ht : (992:ℝ) ≤ r.iz := by exact_mod_cast hz
    linarith only [ht]
  · have ht : 1000*(r.iz:ℝ) ≤ 105*r.lo := by exact_mod_cast hZ
    linarith only [ht]
  · have ht : 32*(r.hi:ℝ) ≤ 100*r.iy := by exact_mod_cast hy
    linarith only [ht]
  · have ht : 2*((r.iy:ℝ)+r.iz) ≤ r.lo := by exact_mod_cast hY
    linarith only [ht]
  · exact div_pos (Nat.cast_pos.mpr h₀) positive
  · rw [div_eq_div_iff (Nat.cast_pos.mpr hk).ne' (by norm_num)]
    exact_mod_cast h₁
  · rw [div_eq_div_iff (Nat.cast_pos.mpr hk).ne' (by norm_num)]
    exact_mod_cast h₂
  · rw [div_eq_div_iff (Nat.cast_pos.mpr hk).ne' (by norm_num)]
    exact_mod_cast h₃
end SpectralChen.Resolvent.Finite.Central85
namespace SignedReflection.Packets.HalfLine.TFlex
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
open SpectralChen.Intervals.Rows.Quadratic.Local
open TFinite (weight average data observe support lattice prime_reading tS tDebit t_active cost)
variable {N d q b k : ℕ} {H R z t h l r w : ℝ} {P J I K A : List ℕ} {U : Bounds}
open ChenLoghat.Wide
open ChenLoghat.Wide.Mixed (trim poly W Source pass main alpha beta)
section
namespace Tile
def Verified80 (L : List ℕ) (m : Tile) : Prop :=
  m.gate ≤ 8192 ∧ log L.prod ≤ 40 ∧
  ((m.way = 0 ∧ ∀ H : ℝ, 80 ≤ H →
    6 * 1.00001 * 2^L.length * baseFee (H/2-m.start) L ≤ m.fee H) ∨
  (∃ (J I : List ℕ) (rev : Bool) (j : ℕ), L = J ++ I ∧
    m.way = (if rev then 2 else 1) ∧ parity rev j ∧ 0.19 ≤ v L ∧
    (J.map g).sum ≤ 1 ∧ 0.0003 + bias rev j J ≤ m.adj ∧
    ∀ H : ℝ, 80 ≤ H → 6 * (fees (H/2-m.start) I J j / v J) ≤ m.fee H))
end Tile
theorem tile80_0 : Tile.Verified80 [] ⟨0,0,18750188,1554015541,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH]
theorem tile80_1 : Tile.Verified80 [] ⟨0,832,18750188,1432139322,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH]
theorem tile80_2 : Tile.Verified80 [] ⟨0,1264,18750188,1368857439,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH]
theorem tile80_3 : Tile.Verified80 [3] ⟨0,256,37500376,3074228730,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp3]
theorem tile80_4 : Tile.Verified80 [3] ⟨0,1056,37500376,2839851386,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp3]
theorem tile80_5 : Tile.Verified80 [3] ⟨0,1464,37500376,2720318941,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp3]
theorem tile80_6 : Tile.Verified80 [5,3] ⟨0,1587,75000751,5489275905,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp15]
theorem tile80_7 : Tile.Verified80 [5,3] ⟨0,1888,75000751,5312906954,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp15]
theorem tile80_8 : Tile.Verified80 [7,5,3] ⟨0,1946,150001501,10849733897,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp105]
theorem tile80_9 : Tile.Verified80 [7,5,3] ⟨0,2272,150001501,10467698826,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp105]
theorem tile80_10 : Tile.Verified80 [11,7,5,3] ⟨1,2408,282222223,19909061258,77075⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[11,7,5],[3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp3,logUp11,logUp7,logUp5]
theorem tile80_11 : Tile.Verified80 [11,7,5,3] ⟨0,2470,300003001,21190706205,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp1155]
theorem tile80_12 : Tile.Verified80 [11,7,5,3] ⟨0,2784,300003001,20454761346,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp1155]
theorem tile80_13 : Tile.Verified80 [13,11,7,5,3] ⟨1,2592,487676768,34353714122,211755⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[13,11,7,5],[3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp3,logUp13,logUp11,logUp7,logUp5]
theorem tile80_14 : Tile.Verified80 [13,11,7,5,3] ⟨1,2688,551515152,38995491613,23203⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp13,logUp11,logUp7]
theorem tile80_15 : Tile.Verified80 [13,11,7,5,3] ⟨0,2944,600006001,41698499981,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp15015]
theorem tile80_16 : Tile.Verified80 [17,13,11,7,5,3] ⟨1,2792,924282829,65834185278,60913⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp17,logUp13,logUp11,logUp7]
theorem tile80_17 : Tile.Verified80 [17,13,11,7,5,3] ⟨0,3584,1200012001,80796830761,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp255255]
theorem tile80_18 : Tile.Verified80 [19,17,13,11,7,5,3] ⟨1,2912,1435893049,102307023494,116369⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile80_19 : Tile.Verified80 [19,17,13,11,7,5,3] ⟨2,3416,2092587047,146505064960,7833⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[19,17,13,11,7],[5,3],true,3,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile80_20 : Tile.Verified80 [19,17,13,11,7,5,3] ⟨0,4096,2400024001,159060289788,0⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  left
  refine ⟨rfl,?_⟩
  intro H hH
  norm_num [Tile.fee,Tile.start,baseFee]
  linarith only [hH,logUp4849845]
theorem tile80_21 : Tile.Verified80 [23,19,17,13,11,7,5,3] ⟨1,3040,2098473135,149046299236,181831⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile80_22 : Tile.Verified80 [23,19,17,13,11,7,5,3] ⟨2,3592,3559751238,249641971159,13462⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13,11,7],[5,3],true,3,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile80_23 : Tile.Verified80 [23,19,17,13,11,7,5,3] ⟨2,2760,1141526187,80875302786,635601⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13,11],[7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tile80_24 : Tile.Verified80 [23,19,17,13,11,7,5,3] ⟨1,3360,2736437768,192420813965,46592⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13,11],[7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tile80_25 : Tile.Verified80 [23,19,17,13,11,7,5,3] ⟨2,3144,1744965623,122416799848,281585⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[23,19,17,13],[11,7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp1155,logUp23,logUp19,logUp17,logUp13]
theorem tile80_26 : Tile.Verified80 [29,23,19,17,13,11,7,5,3] ⟨2,2456,923815485,66109255352,1957785⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13,11,7],[5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile80_27 : Tile.Verified80 [29,23,19,17,13,11,7,5,3] ⟨1,3176,2918606193,206186645309,248731⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile80_28 : Tile.Verified80 [29,23,19,17,13,11,7,5,3] ⟨2,3816,5712345784,397835298684,20473⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13,11,7],[5,3],true,3,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile80_29 : Tile.Verified80 [29,23,19,17,13,11,7,5,3] ⟨1,3488,3937034753,276025387980,71637⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13,11],[7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tile80_30 : Tile.Verified80 [29,23,19,17,13,11,7,5,3] ⟨2,3224,2182479134,152569783443,399590⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[29,23,19,17,13],[11,7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp1155,logUp29,logUp23,logUp19,logUp17,logUp13]
theorem tile80_31 : Tile.Verified80 [31,29,23,19,17,13,11,7,5,3] ⟨1,3248,3911207564,276253570056,324611⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile80_32 : Tile.Verified80 [31,29,23,19,17,13,11,7,5,3] ⟨2,3968,8727287825,606221958240,29549⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13,11,7],[5,3],true,3,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile80_33 : Tile.Verified80 [31,29,23,19,17,13,11,7,5,3] ⟨2,2872,1654328403,116694294870,1016034⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13,11],[7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tile80_34 : Tile.Verified80 [31,29,23,19,17,13,11,7,5,3] ⟨1,3536,5415793671,381000080999,102170⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13,11],[7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tile80_35 : Tile.Verified80 [31,29,23,19,17,13,11,7,5,3] ⟨1,3936,7632061834,530512704163,39552⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[31,29,23,19,17,13],[11,7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp1155,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13]
theorem tile80_36 : Tile.Verified80 [37,31,29,23,19,17,13,11,7,5,3] ⟨2,2536,1250424745,89265685254,2603101⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[37,31,29,23,19,17,13,11,7],[5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile80_37 : Tile.Verified80 [37,31,29,23,19,17,13,11,7,5,3] ⟨1,3352,5076870544,356999952837,399308⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[37,31,29,23,19,17,13,11,7],[5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp15,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11,logUp7]
theorem tile80_38 : Tile.Verified80 [37,31,29,23,19,17,13,11,7,5,3] ⟨2,3296,3124589794,218366882217,654988⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[37,31,29,23,19,17,13],[11,7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp1155,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13]
theorem tile80_39 : Tile.Verified80 [41,37,31,29,23,19,17,13,11,7,5,3] ⟨2,2960,2206460554,155086391086,1378888⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[41,37,31,29,23,19,17,13,11],[7,5,3],true,1,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp41,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
theorem tile80_40 : Tile.Verified80 [41,37,31,29,23,19,17,13,11,7,5,3] ⟨1,3672,9238041769,649452720770,167968⟩ := by
  refine ⟨by decide, logAny (by decide) (by decide), ?_⟩
  right
  refine ⟨[41,37,31,29,23,19,17,13,11],[7,5,3],false,2,rfl,rfl,by norm_num [parity],?_,?_,?_,?_⟩
  · norm_num [v,g]
  · norm_num [g]
  · norm_num [bias,sg,Mixed.main,poly,v,g,Tile.adj]
  · intro H hH
    norm_num [fees,baseFee,Tile.start,Tile.fee,v,g,alpha,beta,poly,Mixed.disc]
    linarith only [hH,logUp105,logUp41,logUp37,logUp31,logUp29,logUp23,logUp19,logUp17,logUp13,logUp11]
set_option maxHeartbeats 5000000 in
lemma menu_check_eighty (i : ℕ) (hi : i ≤ 29) :
    ∀ m ∈ menu i, Tile.Verified80 (opening.drop (29-i)) m := by
  interval_cases i
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_0,tile80_1,tile80_2,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_3,tile80_4,tile80_5,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_6,tile80_7,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_8,tile80_9,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_10,tile80_11,tile80_12,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_13,tile80_14,tile80_15,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_16,tile80_17,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_18,tile80_19,tile80_20,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_21,tile80_22,tile80_23,tile80_24,tile80_25,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_26,tile80_27,tile80_28,tile80_29,tile80_30,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_31,tile80_32,tile80_33,tile80_34,tile80_35,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_36,tile80_37,tile80_38,by simp⟩
  · simp only [menu,List.forall_mem_cons]
    exact ⟨tile80_39,tile80_40,by simp⟩
  all_goals simp [menu]
theorem menu_valid_eighty : ∀ L : List ℕ, L <:+ opening → ∀ m ∈ menu L.length, Tile.Verified80 L m := by
  intro L hL
  have hn : L.length ≤ 29 := hL.length_le
  have he : opening.drop (29-L.length) = L := by
    change opening.drop (opening.length - L.length) = L
    obtain ⟨J,hj⟩ := hL
    rw [←hj,List.length_append,Nat.add_sub_cancel,List.drop_left]
  have ht := menu_check_eighty L.length hn
  rw [he] at ht
  exact ht
end
section
open SpectralChen
open SpectralChen.Lanes
namespace Tile
variable {m : Tile} {cfg : OpeningGroup} {X : Pair} {x : ℝ}
set_option maxHeartbeats 5000000 in
lemma prices_eighty (ht : Tables cfg.K cfg.n (fast cfg.K cfg.n) (slow cfg.K cfg.n))
    (hH : 80 ≤ (cfg.H:ℝ)) (ha : m.applies cfg = true) (hk : k < cfg.n) :
    m.fee cfg.H * exp (-(k*(1/(cfg.K:ℝ)))) + m.adj ≤ val (lane (m.bank cfg) k) := by
  have hH' : 80 ≤ cfg.H := by exact_mod_cast (show (80:ℝ) ≤ cfg.H by linarith only [hH])
  have hA : m.fee cfg.H ≤ (m.upA cfg:ℝ)/Lanes.S := by
    have h₀ := rounding ((m.a*(cfg.H-80)+m.b)*Lanes.S) 10000000 (by decide)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hH',Nat.cast_ofNat,Nat.cast_ofNat] at h₀
    rw [le_div_iff₀ Lanes.positive]
    unfold fee upA
    linarith only [h₀]
  have hC : m.adj ≤ (m.upC:ℝ)/Lanes.S := by
    have h₀ := rounding (m.c*Lanes.S) 10000000 (by decide)
    rw [Nat.cast_mul,Nat.cast_ofNat] at h₀
    rw [le_div_iff₀ Lanes.positive]
    unfold adj upC
    linarith only [h₀]
  rw [applies,decide_eq_true_eq] at ha
  obtain ⟨L,r,hK,hf⟩ := ht.main
  have h₁ : exp (-(k*(1/(cfg.K:ℝ)))) ≤ lane (fast cfg.K cfg.n) k / (expUnit:ℝ) := by
    have h₂ := hf.half hk
    rw [show (-(k*(1/(cfg.K:ℝ)))) = -(k*(1/(L:ℝ)))/2 by
      rw [hK,Nat.cast_mul,Nat.cast_ofNat];ring]
    exact h₂
  have hs : ∀ i < cfg.n, lane (fill cfg.n Lanes.E) i ≤ Lanes.E := by
    intro i hi
    rw [lane_fill hi (by decide : Lanes.E < Lanes.B)]
  rw [Lanes.val,bank,lane_quote hk ha.1 ha.2 ht.fast_max hs,lane_fill hk (by decide : Lanes.E < Lanes.B)]
  apply (add_le_add (mul_le_mul_of_nonneg_right hA (exp_pos _).le) hC).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ (m.upA cfg:ℝ)/Lanes.S))
    (le_refl ((m.upC:ℝ)/Lanes.S))).trans
  apply le_trans _ (div_le_div_of_nonneg_right
    (rounded_ratio (m.upA cfg*lane (fast cfg.K cfg.n) k + m.upC*Lanes.E)) Lanes.positive.le)
  push_cast
  change _ ≤ ((m.upA cfg:ℝ) * lane (fast cfg.K cfg.n) k + m.upC * (expUnit:ℝ)) / expUnit / Lanes.S
  have hp := expUnit_pos
  have hS := Lanes.positive
  exact le_of_eq (by field_simp)
end Tile
end
end SignedReflection.Packets.HalfLine.TFlex
namespace SpectralChen.Resolvent.Finite
open SignedStep
set_option maxHeartbeats 5000000 in
private theorem error_advance90 {g l a b a₀ b₀ C : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1/2) (hl : 0 ≤ l) (hl' : l ≤ 1/100)
    (hc : 0 ≤ C)
    (ha : |a-a₀| ≤ 1.8*l*(g*C)) (hb : |b-b₀| ≤ 1.8*l*C)
    (ha₀ : |a₀| ≤ g*C) (hb₀ : |b₀| ≤ C) :
    |(1+g*l)*a - g*l*b - a₀| ≤ 3.35*l*(g*C) := by
  have he : (1+g*l)*a - g*l*b - a₀ =
      (a-a₀) + (g*l*a - g*l*b) := by ring
  have ha' : |a| ≤ 1.8*l*(g*C)+g*C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ha,abs_le.mp ha₀]
  have hb' : |b| ≤ 1.8*l*C+C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hb,abs_le.mp hb₀]
  have hsmall : 1.8*l*g + g + 1.8*l + 1 ≤ 1.55 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hg') (sub_nonneg.mpr hl')]
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add ha (abs_sub _ _)).trans
  rw [abs_mul (g*l) a,abs_mul (g*l) b,abs_of_nonneg (mul_nonneg hg hl)]
  have hgl := mul_nonneg hg hl
  apply (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left ha' hgl)
    (mul_le_mul_of_nonneg_left hb' hgl))).trans
  linarith only [mul_le_mul_of_nonneg_left hsmall (mul_nonneg hgl hc)]
variable {N : ℕ} {A : List ℕ} {F : Average} {C : ℝ}
set_option maxHeartbeats 5000000 in
theorem all_error90 (h : HitsBound N F A C) (hc : 0 ≤ C)
    (hA : ∀ p ∈ A, 3 ≤ p) {l : ℕ → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 1/100 ∧ l (i+1) = l i / 2) (i : ℕ) :
    |F (packet (hit N) g l i A) - F (bits N A)| ≤
      3.35*l i*(C*(A.map g).prod) := by
  cases A with
  | nil =>
    have he : packet (hit N) g l i [] = bits N [] := by
      funext ω; simp [packet,bits]
    rw [he,sub_self,abs_zero]
    simp only [List.map_nil,List.prod_nil,mul_one]
    have := (hl i).1
    positivity
  | cons p A =>
    have ha : ∀ q ∈ A, 3 ≤ q := fun q hq => hA q (List.mem_cons_of_mem _ hq)
    have hp : (3:ℝ) ≤ p := by exact_mod_cast hA p (List.mem_cons_self ..)
    have hg : 0 ≤ g p := div_nonneg (by norm_num) (by linarith)
    have hg' : g p ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h₀ : HitsBound N F A C := fun J hJ => h J (List.Sublist.cons p hJ)
    let G := restrictBy F (hit N p)
    have h₁ : HitsBound N G A (g p*C) := by
      intro J hJ
      have hj := h (p::J) (List.Sublist.cons_cons p hJ)
      have he : G (bits N J) = F (bits N (p::J)) := by
        unfold G
        rw [restrictBy_apply]
        congr 1
      rw [he]
      simpa only [List.map_cons,List.prod_cons,mul_assoc,mul_left_comm,mul_comm] using hj
    have hp₀ := all_error99 h₀ hc ha hl (i+1)
    have hp₁ := all_error99 h₁ (mul_nonneg hg hc) ha hl (i+1)
    have hprod : 0 ≤ (A.map g).prod := by
      apply List.prod_nonneg
      intro a ha'
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha'
      exact (g_pos (show 3 ≤ q by have := ha q hq; omega)).1.le
    have hEq : packet (hit N) g l i (p::A) =
        (1+g p*l i) • (fun ω => hit N p ω * packet (hit N) g l (i+1) A ω) -
        (g p*l i) • packet (hit N) g l (i+1) A := by
      funext ω
      simp only [packet,reading,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    have hb : F (bits N (p::A)) = G (bits N A) := by
      unfold G
      rw [restrictBy_apply]
      congr 1
    have hr : C * ((p::A).map g).prod = g p * (C * (A.map g).prod) := by
      simp [mul_left_comm]
    rw [hr,hEq,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hb]
    apply error_advance90 hg hg' (hl i).1 (hl i).2.1 (mul_nonneg hc hprod)
      (b₀ := F (bits N A)) (a := G (packet (hit N) g l (i+1) A))
    · rw [(hl i).2.2,mul_assoc (g p)] at hp₁
      linarith only [hp₁]
    · rw [(hl i).2.2] at hp₀
      linarith only [hp₀]
    · rw [←mul_assoc]
      exact h₁ A (List.Sublist.refl A)
    · exact h₀ A (List.Sublist.refl A)
end SpectralChen.Resolvent.Finite
namespace ChenTent
namespace Middle
open Finset Real
variable {N : ℕ}
lemma size85 (hL : 85 ≤ Real.log N) : 10^10 ≤ N := by
  have hp : (0:ℝ) < N := by
    by_cases hz : N = 0
    · norm_num [hz] at hL
    · positivity
  have h : (10:ℝ)^10 ≤ N := calc
    _ ≤ (2:ℝ)^40 := by norm_num
    _ ≤ (exp 1)^40 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
    _ = exp ((40:ℕ)*(1:ℝ)) := (exp_nat_mul _ _).symm
    _ ≤ _ := (exp_le_exp.mpr (show (40:ℕ)*(1:ℝ) ≤ Real.log N by
      push_cast; linarith only [hL])).trans_eq (exp_log hp)
  exact_mod_cast h
end Middle
namespace TAux
section
open Finset Real ArithmeticFunction DirichletCharacter
open SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
open scoped Classical
variable {N X n d f : ℕ}
set_option maxHeartbeats 5000000 in
private lemma error_at85 (hx : 0 < X) (hd : 0 < d) (hdx : d ≤ X)
    (χ : DirichletCharacter ℂ d) (N t : ℕ) (heq : X = N/4) :
    ‖(clean N X t : ℂ) * χ t - (raw X t : ℂ) * χ.primitiveCharacter t‖ ≤
      (if ⌊(N:ℝ)/4⌋₊ < t ∧ t ≤ ⌊3*(N:ℝ)/4⌋₊ ∧ ¬t.Prime then 2*vonMangoldt t else 0) +
      (if t ∣ N then 2*vonMangoldt t else 0) := by
  have hpos : 0 ≤ 2 * vonMangoldt t := mul_nonneg (by norm_num) vonMangoldt_nonneg
  have hlo : 0 ≤ (if ⌊(N:ℝ)/4⌋₊ < t ∧ t ≤ ⌊3*(N:ℝ)/4⌋₊ ∧ ¬t.Prime then 2*vonMangoldt t else 0) :=
    ite_nonneg hpos le_rfl
  have hhi : 0 ≤ (if t ∣ N then 2*vonMangoldt t else 0) := ite_nonneg hpos le_rfl
  by_cases ht : tent X t = 0
  · simpa only [clean,raw,ht,mul_zero,ite_self,Complex.ofReal_zero,zero_mul,sub_self,norm_zero]
      using add_nonneg hlo hhi
  obtain ⟨hlt,hu⟩ := tent_support hx ht
  by_cases hc : t.Prime ∧ t.Coprime N
  · have hcd : t.Coprime d := hc.1.coprime_iff_not_dvd.mpr (fun h =>
      hlt.not_ge ((Nat.le_of_dvd hd h).trans hdx))
    have heq : χ.primitiveCharacter t = χ t := by
      simpa using χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hcd)
    rw [clean,ite_eq_left hc,heq,sub_self,norm_zero]
    exact add_nonneg hlo hhi
  have hw : 0 ≤ raw X t := mul_nonneg vonMangoldt_nonneg (tent_bounds hx t).1
  rw [clean,ite_eq_right hc,Complex.ofReal_zero,zero_mul,zero_sub,norm_neg,norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  refine (mul_le_of_le_one_right hw (χ.primitiveCharacter.norm_le_one _)).trans ?_
  have he : raw X t ≤ 2 * vonMangoldt t := by
    rw [raw,mul_comm]
    exact mul_le_mul_of_nonneg_right (tent_bounds hx t).2 vonMangoldt_nonneg
  by_cases hp : t.Prime
  · have hdiv : t ∣ N := by
      by_contra h
      exact hc ⟨hp,hp.coprime_iff_not_dvd.mpr h⟩
    rw [ite_eq_left hdiv]
    exact he.trans (le_add_of_nonneg_left hlo)
  · have hpos : ⌊(N:ℝ)/4⌋₊ < t := by
      have hf : (↑⌊(N:ℝ)/4⌋₊:ℝ) ≤ (N:ℝ)/4 := Nat.floor_le (by positivity)
      have ha : (N:ℝ) < 4*t := by exact_mod_cast (show N < 4*t by omega)
      exact_mod_cast (show (↑⌊(N:ℝ)/4⌋₊:ℝ) < (t:ℝ) by linarith only [hf,ha])
    have hb : 4*(t:ℝ) ≤ 3*N := by exact_mod_cast (show 4*t ≤ 3*N by omega)
    have hle : t ≤ ⌊3*(N:ℝ)/4⌋₊ := Nat.le_floor (by linarith only [hb])
    rw [ite_eq_left (And.intro hpos (And.intro hle hp))]
    exact he.trans (le_add_of_nonneg_right hhi)
set_option maxHeartbeats 5000000 in
theorem clean_cost85 (hL : 85 ≤ Real.log N) (hn : 0 < N) (hx : 0 < X) (hd : 0 < d) (hdx : d ≤ X)
    (χ : DirichletCharacter ℂ d) (heq : X = N/4) :
    ‖transform N (clean N X) χ - transform N (raw X) χ.primitiveCharacter‖ ≤
      1.426 * √N + 2 * Real.log N := by
  have hpow := ChenLoghat.Correction.clipped_power_cost hn (by linarith only [hL])
  have hdiv : ∑ t ∈ (range N).filter (fun t => t ∣ N), vonMangoldt t ≤ Real.log N := by
    rw [← vonMangoldt_sum]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro t ht
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ht).2,hn.ne'⟩
  rw [transform,transform,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ => error_at85 hx hd hdx χ N t heq)).trans ?_)
  rw [sum_add_distrib,← sum_filter,← sum_filter,← mul_sum,← mul_sum]
  linarith only [hpow,hdiv]
end
section
namespace Clock
open Real SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
variable {N X n d f : ℕ}
set_option maxHeartbeats 5000000 in
lemma clean_bound85 [NeZero d] (hL : 85 ≤ Real.log N) (hdx : d ≤ N/4) {l : ℝ} (hl : 10 ≤ l) (hd : log d ≤ l)
    (χ : DirichletCharacter ℂ d) :
    ‖transform N (clean N (N/4)) χ - center (N/4) χ.conductor‖ ≤
      2.69 * √N + 1.875 * √N * l := by
  have hn := Middle.size85 hL
  have hx : 10^8 ≤ N/4 := by omega
  have hf : log (χ.conductor:ℝ) ≤ l :=
    (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
      (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) χ.conductor_dvd_level))).trans hd
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 := clean_cost85 (N:=N) (X:=N/4) hL (by omega) (by omega) (NeZero.pos _) hdx χ rfl
  have h2 := raw_bound hx (by omega : 4*(N/4) ≤ N) hl hf χ.primitiveCharacter_isPrimitive
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (transform N (raw (N/4)) χ.primitiveCharacter) _).trans
  have hs := ChenLoghat.Correction.large_root (by linarith only [hL] : 21 ≤ Real.log N)
  linarith only [h1,h2,hs.1,hs.2]
end Clock
end
end TAux
end ChenTent
namespace SignedReflection
namespace Packets.HalfLine
namespace TFlex
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base98)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
open SpectralChen.Intervals.Rows.Quadratic.Local
open TFinite (weight average data observe support lattice prime_reading tS tDebit t_active cost)
variable {N d q b k : ℕ} {H R z t h l r w : ℝ} {P J I K A : List ℕ} {U : Bounds}
section
lemma support_quarter85 [NeZero d] (hL : 85 ≤ log N) (hdx : d ≤ N/4) :
    Support N d (TFinite.weight N) := by
  have hn := ChenTent.Middle.size85 hL
  intro n _ he
  have hc : ChenTent.clean N (N/4) n ≠ 0 := by
    intro h
    exact he (by simp [TFinite.weight,h])
  obtain ⟨hp,_,_,_,_⟩ := ChenTent.clean_support (by omega) hc
  have ht : ChenTent.tent (N/4) n ≠ 0 := fun h => hc (by simp [ChenTent.clean,ChenTent.raw,h])
  have hx := (ChenTent.tent_support (by omega : 0 < N/4) ht).1
  exact hp.coprime_iff_not_dvd.mpr fun hv => hx.not_ge
    ((Nat.le_of_dvd (NeZero.pos d) hv).trans hdx)
set_option maxHeartbeats 5000000 in
lemma band_price85 [NeZero d] (hL : 85 ≤ log N) (hdx : d ≤ N/4)
    (hl : 10 ≤ l) (hd : log d ≤ l) :
    Band N d (TFinite.weight N) ((N:ℝ)/6) (√N * (0.625*l + 0.90)) := by
  have hn := ChenTent.Middle.size85 hL
  intro χ
  have hχ := ChenTent.TAux.Clock.clean_bound85 hL hdx hl hd χ
  have he : transform N (TFinite.weight N) χ =
      transform N (ChenTent.clean N (N/4)) χ / 3 := by
    unfold transform TFinite.weight
    rw [sum_div]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  have hc : ‖ChenTent.center (N/4) χ.conductor / 3 -
      (if χ = 1 then (((N:ℝ)/6:ℝ):ℂ) else 0)‖ ≤ 1 := by
    unfold ChenTent.center
    simp only [← DirichletCharacter.eq_one_iff_conductor_eq_one]
    split
    · rw [show (2*(↑(N/4:ℕ):ℂ)/3 - (((N:ℝ)/6:ℝ):ℂ)) =
          ((2*(↑(N/4:ℕ):ℝ)/3 - (N:ℝ)/6:ℝ):ℂ) by push_cast; ring,
          Complex.norm_real,Real.norm_eq_abs,abs_le]
      have hu' : (N:ℝ) ≤ 4*((N/4:ℕ):ℝ)+3 := by exact_mod_cast (show N ≤ 4*(N/4)+3 by omega)
      have hl : 4*((N/4:ℕ):ℝ) ≤ N := by exact_mod_cast (show 4*(N/4) ≤ N by omega)
      constructor <;> linarith only [hu',hl]
    · norm_num
  rw [he]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ChenTent.center (N/4) χ.conductor/3) _).trans
  rw [←sub_div,norm_div]
  norm_num at hc ⊢
  have hs := ChenTent.Middle.root_size (by omega : 10^8 ≤ N)
  linarith only [hχ,hc,hs]
end
section
open ChenLoghat.Wide
open ChenLoghat.Wide.Mixed (trim poly W Source pass main alpha beta)
section
set_option maxHeartbeats 5000000 in
theorem inlet85 (hL : 85 ≤ log N) (hl : 10 ≤ l) (hd : log d ≤ l) (hne : 0 < d)
    (hnd : (J ++ I).Nodup) (hp : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (hc : (J ++ I).prod*d ≤ N/4) :
    Source N (masked N I (TFinite.weight N)) J d (prob N I * ((N:ℝ)/6))
      (2^I.length * v I * √N * baseFee l I) (slope N I) := by
  have hi : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d :=
    fun p hh => hp p (List.mem_append_right _ hh)
  have hj : ∀ p ∈ J, p.Prime := fun p hh => (hp p (List.mem_append_left _ hh)).1
  have hI := list_primes_pos (fun p hh => (hi p hh).1)
  have hJ := list_primes_pos hj
  rw [List.prod_append,mul_comm J.prod,mul_assoc] at hc
  have : NeZero (I.prod*(J.prod*d)) := ⟨(Nat.mul_pos hI (Nat.mul_pos hJ hne)).ne'⟩
  have hsup := support_quarter85 hL hc
  constructor
  · exact fun n hn hw => hsup.drop n hn (left_ne_zero_of_mul hw)
  · intro e he
    have hepos := Nat.pos_of_dvd_of_pos he hJ
    have hdep := Nat.mul_pos hepos hne
    have : NeZero (e*d) := ⟨hdep.ne'⟩
    have hdv : e*d ∣ J.prod*d := Nat.mul_dvd_mul_right he d
    have hs : Support N (I.prod*(e*d)) (TFinite.weight N) :=
      fun n hn hw => (hsup n hn hw).of_dvd_right (Nat.mul_dvd_mul_left _ hdv)
    obtain ⟨_,hnt,hdis⟩ := List.nodup_append.mp hnd
    have hi' : ∀ p ∈ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime (e*d) := by
      intro p ht
      obtain ⟨h₁,h₂,h₃⟩ := hi p ht
      exact ⟨h₁,h₂,Nat.coprime_mul_iff_right.mpr
        ⟨(head_coprime h₁ (fun hh => hdis p hh p ht rfl) hj).of_dvd_right he,h₃⟩⟩
    have hb : 0 ≤ √N*(0.625*(l+log e)+0.90) := by
      apply mul_nonneg (sqrt_nonneg _)
      linarith only [hl, log_natCast_nonneg e]
    have hlocal : ∀ f : ℕ, f ∣ I.prod → Band N (f*(e*d)) (TFinite.weight N)
        ((N:ℝ)/6) (√N*(0.625*(l+log e)+0.90) + √N*0.625 * log f) := by
      intro f ht
      have hpos := Nat.pos_of_dvd_of_pos ht hI
      have : NeZero (f*(e*d)) := ⟨(Nat.mul_pos hpos hdep).ne'⟩
      have h₁ := Nat.le_of_dvd (Nat.mul_pos hI (Nat.mul_pos hJ hne)) (Nat.mul_dvd_mul ht hdv)
      have h₂ : 10 ≤ l+log e+log f := by
        linarith only [hl,log_natCast_nonneg e,log_natCast_nonneg f]
      have h₃ : log ↑(f*(e*d):ℕ) ≤ l+log e+log f := by
        rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
          log_mul (by positivity) (by positivity)]
        linarith only [hd]
      apply (band_price85 hL (h₁.trans hc) h₂ h₃).widen
      exact le_of_eq (by ring)
    apply (Band.ladder hnt hi' hb (show 0 ≤ √N*0.625 by positivity) hlocal hs).widen
    unfold baseFee slope
    exact le_of_eq (by ring)
set_option maxHeartbeats 5000000 in
theorem mix85 (hL : 85 ≤ log N) (hl : 10 ≤ l) (hd : log d ≤ l) (hne : 0 < d)
    (hnd : (J ++ I).Nodup) (hp : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (hc : (J ++ I).prod*d ≤ N/4) (hN : N.Coprime d)
    (hs : (J.map g).sum ≤ 1) (k : ℕ) :
    |ap N d (W N (masked N I (TFinite.weight N)) k J []) -
      prob N I * ((N:ℝ)/6) * main k J / d.totient| ≤ v I * √N * fees l I J k := by
  have h := inlet85 hL hl hd hne hnd hp hc
  have : NeZero d := ⟨hne.ne'⟩
  have hh : ∀ p ∈ J, p.Prime ∧ 3 ≤ p ∧ p.Coprime d :=
    fun p h' => hp p (List.mem_append_left _ h')
  have hm' := pass h (List.nodup_append.mp hnd).1 hh (R:=[]) (by simp) (by simpa using hs) k
  have hb := hm'.ap_bound hN
  simp only [Mixed.A,Mixed.D,Mixed.smooth,List.map_nil,List.append_nil] at hb
  apply hb.trans
  unfold slope fees alpha beta
  exact le_of_eq (by ring)
variable {rev : Bool} {j : ℕ} {L : List ℕ}
set_option maxHeartbeats 5000000 in
lemma focal85 {C : ℝ} (hJc : prob N J ≤ C * v J) (hL : 85 ≤ log N) (hl : 10 ≤ l) (hd : log d ≤ l) (hne : 0 < d)
    (hnd : (J ++ I).Nodup) (hp : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (hc : (J ++ I).prod*d ≤ N/4) (hN : N.Coprime d)
    (hs : (J.map g).sum ≤ 1) (hr : parity rev j) :
    sg rev * (ap N d (masked N (J ++ I) (TFinite.weight N)) -
      prob N (J ++ I) * ((N:ℝ)/6) / d.totient) ≤
      prob N (J ++ I) * ((N:ℝ)/6) / d.totient * bias rev j J +
      C * (v I * √N * fees l I J j) := by
  have hn := ChenTent.Middle.size85 hL
  have hJ : ∀ p ∈ J, 3 ≤ p := fun p ht => (hp p (List.mem_append_left _ ht)).2.1
  have hI : ∀ p ∈ I, 3 ≤ p := fun p ht => (hp p (List.mem_append_right _ ht)).2.1
  obtain ⟨hJd,hId,_⟩ := List.nodup_append.mp hnd
  obtain ⟨a,_,c⟩ := prob_range (N:=N) hJd hJ
  have hpj := c.le.trans a
  have hvi := (prob_range (N:=N) hId hI).2.2
  have ht := clip (d:=d) (I:=I) (by omega : 4 ≤ N) hJ hJd hr
  have hm := mix85 hL hl hd hne hnd hp hc hN hs j
  have hu : sg rev * (ap N d (W N (masked N I (TFinite.weight N)) j J []) -
      prob N I * ((N:ℝ)/6) * main j J / d.totient) ≤ v I * √N * fees l I J j := by
    cases rev
    · simpa [sg] using (abs_le.mp hm).2
    · simp only [sg,ite_true,neg_one_mul]; linarith only [(abs_le.mp hm).1]
  have hfee := fees_pos hJ hl I j
  have hr' := (mul_le_mul_of_nonneg_left hu hpj).trans
    (mul_le_mul_of_nonneg_right hJc (by positivity))
  apply le_of_mul_le_mul_left _ c
  rw [Mixed.prob_mul N hnd,bias,
    show v J * (prob N J * prob N I * ((N:ℝ)/6) / d.totient *
        (sg rev * (main j J / v J - 1)) + C * (v I * √N * fees l I J j)) =
      prob N J * prob N I * ((N:ℝ)/6) / d.totient *
        (sg rev * (main j J - v J)) + C * v J * (v I * √N * fees l I J j) by
          have hf := Nat.totient_pos.mpr hne
          field_simp]
  simp only [div_eq_mul_inv] at ht hr' ⊢
  linarith only [ht,hr']
end
section
variable {rev : Bool} {j : ℕ} {L : List ℕ}
set_option maxHeartbeats 5000000 in
lemma quarter85 (hn : 0 < N) (hL : 85 ≤ log N) (hd : 0 < d)
    (h : log d ≤ log N/2) (hP : 0 < L.prod) (hl : log L.prod ≤ 40) :
    L.prod * d ≤ N/4 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  have hp : log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have ht : ((L.prod*d*4:ℕ):ℝ) ≤ N := by
    rw [← log_le_log_iff (by positivity) (by positivity),Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    linarith only [hp,h,hl,hL]
  exact_mod_cast ht
set_option maxHeartbeats 5000000 in
theorem slice85 (B : Base98 N q b z P) (hL : 85 ≤ log N)
    (hR : P ++ seven = K ++ L) (hA : A.Nodup) (hs : A ⊆ K) (ha : ∀ p ∈ A, ¬p ∣ N)
    (hf : log ↑(q*A.prod:ℕ) ≤ log N / 2) (hl : log ↑(q*A.prod:ℕ) ≤ l)
    (hsize : log L.prod ≤ 40) : Slice N q P K L A l := by
  have hk : A ⊆ P ++ seven := by rw [hR]; exact List.Subset.trans hs (List.subset_append_left _ _)
  have hi : L ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
  obtain ⟨hj,hqj⟩ := B.arith hk
  obtain ⟨hip,_⟩ := B.arith hi
  have hd := B.nodup
  rw [hR] at hd
  obtain ⟨_,hid,hdis⟩ := List.nodup_append.mp hd
  have hh : ∀ p ∈ L, Nat.Prime p ∧ 3 ≤ p ∧ p.Coprime (q * A.prod) := by
    intro p hp
    refine ⟨hip p hp,((B.cover p).mp (hi hp)).2.1, Nat.coprime_mul_iff_right.mpr
        ⟨(B.clear p (hi hp)).symm,head_coprime (hip p hp) ?_ hj⟩⟩
    exact fun h' => hdis p (hs h') p hp rfl
  have hne := Nat.mul_pos B.positive (list_primes_pos hj)
  have hc := Nat.coprime_mul_iff_right.mpr ⟨B.unit,list_coprime (J:=A)
    (fun p hv => ((hj p hv).coprime_iff_not_dvd.mpr (ha p hv)).symm)⟩
  refine ⟨hne,hl,hR,hid,hh,quarter85 B.hn hL hne hf (list_primes_pos hip) hsize,
    hc,?_,TFinite.observe hqj hA hj ha⟩
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  have hφ : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr B.positive)
  have hφ' : (0:ℝ) < (A.prod.totient:ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (list_primes_pos hj))
  rw [joint_reference hR B.nodup hA hs ha,Nat.totient_mul hqj,Nat.cast_mul,← totient_list hA hj]
  field_simp
end
end
end TFlex
namespace TFinite
open SpectralChen.Intervals.Rows hiding Bounds Fits
open SpectralChen.Intervals.Rows.Quadratic
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.SignedStep
open SpectralChen.Lanes (outerList view shift_time val antiCheck)
open SignedReflection.Packets.FinitePrime (Base98)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q k : ℕ} {P : List ℕ} {z t w : ℝ} {U : Bounds}
set_option maxHeartbeats 5000000 in
theorem tPrime_root85 (hL : 85 ≤ log N)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) (he : Even N) :
    average N q (prefixMask N (P ++ seven)) =
      tS N z q / ((N:ℝ)/6) := by
  have hn : 100000 ≤ N := (Early.above (by linarith only [hL] : 21 < log N)).le
  unfold average tS
  rw [rows,sum_div,sum_filter]
  change (∑ n ∈ range N, (if q ∣ N-n then (ChenTent.clean N (N/4) n / 3) / ((N:ℝ)/6)
    else 0) * prefixMask N (P ++ seven) (residue N n)) = _
  refine sum_congr rfl fun n hm => ?_
  have hn' := mem_range.mp hm
  rw [mask_value _ hn',ChenTent.clean]
  by_cases hp : n.Prime
  · by_cases hc : n.Coprime N
    · by_cases ht : ChenTent.tent (N/4) n = 0
      · simp [ht,ChenTent.raw,Cell.tWeight]
      obtain ⟨hl,hu⟩ := ChenTent.tent_support (by omega : 0 < N/4) ht
      have ha : 53 < n := by omega
      have hb : 1 < N-n := by omega
      have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [ite_eq_left (show n.Prime ∧ n.Coprime N from ⟨hp,hc⟩)]
      by_cases hr : rough z (N-n)
      · have hh := (tMask hcover he hn' hc).mpr hr
        have hs : n.Prime ∧ n.Coprime N ∧ (Window.first = Window.first → 53 < n) ∧
            (Window.first ≠ Window.tail → 1 < N-n) ∧ (∀ p ∈ (N-n).primeFactors, z < (p:ℝ)) :=
          ⟨hp,hc,fun _ => ha,fun _ => hb,hr⟩
        rw [ite_eq_left hh,mul_one,ite_eq_left hs]
        by_cases hd : q ∣ N-n
        · simp only [ite_eq_left hd,ChenTent.raw,Cell.tWeight,
            ArithmeticFunction.vonMangoldt_apply_prime hp]
          rw [←mul_div_assoc]
        · simp only [ite_eq_right hd,zero_div]
      · have hh := mt (tMask hcover he hn' hc).mp hr
        rw [ite_eq_right hh,mul_zero,ite_eq_right (fun h => hr h.2.2.2.2)]
    · simp [hc]
  · simp [hp]
set_option maxHeartbeats 5000000 in
theorem prime_identity85 (hn : 4 ≤ N) (hL : 85 ≤ log N) (he : Even N) (hq : 0 < q)
    (hP : (P++seven).Nodup)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) :
    tS N z q * (q.totient : ℝ) = B .first N z *
      (1 + value (data N q z P) 1 (P++seven) []) := by
  have hv := v_pos (I:=P) fun p hp => ((hcover p).mp (by simp [hp])).2.1
  have hV := V_pos N z
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hfac : (data N q z P).factor [] =
      q.totient / ((V N z / v (P ++ seven)) * (1:ℝ)) * 1 := rfl
  simp only [value,E,SpectralChen.SignedStep.measure,hfac]
  simp only [data,mul_one,LinearMap.sub_apply,packet,B]
  rw [tPrime_root85 hL hcover he,reference_value hP hcover]
  field_simp
  ring
set_option maxHeartbeats 5000000 in
theorem prime_reading85 (hn : 4 ≤ N) (hL : 85 ≤ log N) (he : Even N) (hq : 0 < q)
    (hP : (P++seven).Nodup)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hc : Covers (data N q z P) 1 t w [] (P++seven) U)
    (hk : k*w ≤ t - log q) :
    B .first N z * (1 - (U k).2) / q.totient ≤ tS N z q ∧
    tS N z q ≤ B .first N z * (1 + (U k).1) / q.totient := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_iff₀ hφ,le_div_iff₀ hφ,prime_identity85 hn hL he hq hP hcover]
  obtain ⟨hu,hd⟩ := hc [] (by simp) (by simp) k (by
    simpa [Fits,Sample.logProduct,data] using hk)
  have h := (B_pos hn .first z).le
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hd]) h,
    mul_le_mul_of_nonneg_left (by linarith only [hu]) h⟩
end TFinite
end Packets.HalfLine
namespace Reciprocal.S09
namespace Focus
namespace CutKernelFocusExtend108
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨108,109,32,1745,1190616633487936,5859183115209017,5439,256,5136868199044128,155162073838⟩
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
def p167:CPX p:=by
 have h:=prep p160 7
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
def block0:=openRows 11 13824 0x124a20012422000a4220012422000a4220012422000a4220012422000a422000a822000a4a20
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 320 544 true block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 320 544 true table = true :=
  b0.entire p167.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end CutKernelFocusExtend108
namespace CutKernelFocusExtend107
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨107,108,32,1729,1184761953972354,5809643519307942,5397,256,5115105902003466,168426837769⟩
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
def p165:CPX p:=by
 have h:=prep p160 5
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
def block0:=openRows 13 13696 0xa8220012822000a8220012c22000a8220012822000ac22000ac22000a8a2000a822000a822000a8a2000ac220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 318 544 false block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 318 544 false table = true :=
  b0.entire p165.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end CutKernelFocusExtend107
end Focus
namespace Middle
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
open SignedReflection.Packets.HalfLine
set_option maxHeartbeats 5000000 in
theorem effective_250 (N : ℕ) (he : Even N) (hl : 250 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 280 with h280|h280
  · apply effective_block Restart250.verified he
    · change ((250:ℕ):ℝ) ≤ log N
      norm_num
      exact hl
    · change log N < ((280:ℕ):ℝ)
      norm_num
      exact h280
  rcases lt_or_ge (log N) 310 with h310|h310
  · apply effective_block Restart280.verified he
    · change ((280:ℕ):ℝ) ≤ log N
      norm_num
      exact h280
    · change log N < ((310:ℕ):ℝ)
      norm_num
      exact h310
  rcases lt_or_ge (log N) 400 with h400|h400
  · apply effective_block Restart310.verified he
    · change ((310:ℕ):ℝ) ≤ log N
      norm_num
      exact h310
    · change log N < ((400:ℕ):ℝ)
      norm_num
      exact h400
  rcases lt_or_ge (log N) 600 with h600|h600
  · apply effective_block Restart400.verified he
    · change ((400:ℕ):ℝ) ≤ log N
      norm_num
      exact h400
    · change log N < ((600:ℕ):ℝ)
      norm_num
      exact h600
  rcases lt_or_ge (log N) 1200 with h1200|h1200
  · apply effective_block Restart600.verified he
    · change ((600:ℕ):ℝ) ≤ log N
      norm_num
      exact h600
    · change log N < ((1200:ℕ):ℝ)
      norm_num
      exact h1200
  exact central_short_74 N he h1200
end Middle
namespace Near
open Real
set_option maxHeartbeats 5000000 in
theorem effective_227 (N : ℕ) (he : Even N) (hl : 227 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 230 with h230|h230
  · exact effective_block (N:=N) Extend227.verified he
      (by change ((227:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((230:ℕ):ℝ);norm_num;exact h230)
  rcases lt_or_ge (log N) 236 with h236|h236
  · exact effective_block (N:=N) Extend230.verified he
      (by change ((230:ℕ):ℝ) ≤ log N;norm_num;exact h230)
      (by change log N < ((236:ℕ):ℝ);norm_num;exact h236)
  rcases lt_or_ge (log N) 250 with h250|h250
  · exact effective_block (N:=N) Extend236.verified he
      (by change ((236:ℕ):ℝ) ≤ log N;norm_num;exact h236)
      (by change log N < ((250:ℕ):ℝ);norm_num;exact h250)
  exact Middle.effective_250 N he h250
end Near
namespace Adjust
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_190 (N : ℕ) (he : Even N) (hl : 190 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 195 with h195|h195
  · exact claim_book (N:=N) SharpExtend190.verified he (Near.adequate_tight (by decide +kernel))
      (by change ((190:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((195:ℕ):ℝ);norm_num;exact h195)
  rcases lt_or_ge (log N) 200 with h200|h200
  · exact claim_book (N:=N) SharpExtend195.verified he (Near.adequate_tight (by decide +kernel))
      (by change ((195:ℕ):ℝ) ≤ log N;norm_num;exact h195)
      (by change log N < ((200:ℕ):ℝ);norm_num;exact h200)
  rcases lt_or_ge (log N) 206 with h206|h206
  · exact claim_book (N:=N) SharpExtend200.verified he (Near.adequate_tight (by decide +kernel))
      (by change ((200:ℕ):ℝ) ≤ log N;norm_num;exact h200)
      (by change log N < ((206:ℕ):ℝ);norm_num;exact h206)
  rcases lt_or_ge (log N) 216 with h216|h216
  · exact claim_book (N:=N) SharpExtend206.verified he (Near.adequate_tight (by decide +kernel))
      (by change ((206:ℕ):ℝ) ≤ log N;norm_num;exact h206)
      (by change log N < ((216:ℕ):ℝ);norm_num;exact h216)
  rcases lt_or_ge (log N) 227 with h227|h227
  · exact claim_book (N:=N) SharpExtend216.verified he (Near.adequate_tight (by decide +kernel))
      (by change ((216:ℕ):ℝ) ≤ log N;norm_num;exact h216)
      (by change log N < ((227:ℕ):ℝ);norm_num;exact h227)
  exact Near.effective_227 N he h227
end Adjust
namespace Core
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_180 (N : ℕ) (he : Even N) (hl : 180 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 185 with h185|h185
  · exact claim_book (N:=N) CoreExtend180.verified he (adequate_tight hl (by decide +kernel)) (by intro _;linarith only [hl])
      (by change ((180:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((185:ℕ):ℝ);norm_num;exact h185)
  rcases lt_or_ge (log N) 190 with h190|h190
  · exact claim_book (N:=N) CoreExtend185.verified he (adequate_tight hl (by decide +kernel)) (by intro _;linarith only [hl])
      (by change ((185:ℕ):ℝ) ≤ log N;norm_num;exact h185)
      (by change log N < ((190:ℕ):ℝ);norm_num;exact h190)
  exact Adjust.effective_190 N he h190
end Core
namespace Deep
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_161 (N : ℕ) (he : Even N) (hl : 161 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 162 with h162|h162
  · exact claim_book (N:=N) DeepExtend161.verified he (adequate_low (by decide +kernel)) (by intro _;linarith only [hl])
      (by change ((161:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((162:ℕ):ℝ);norm_num;exact h162)
  rcases lt_or_ge (log N) 165 with h165|h165
  · exact claim_book (N:=N) DeepExtend162.verified he (adequate_low (by decide +kernel)) (by intro _;linarith only [hl])
      (by change ((162:ℕ):ℝ) ≤ log N;norm_num;exact h162)
      (by change log N < ((165:ℕ):ℝ);norm_num;exact h165)
  rcases lt_or_ge (log N) 170 with h170|h170
  · exact claim_book (N:=N) DeepExtend165.verified he (adequate_low (by decide +kernel)) (by intro _;linarith only [hl])
      (by change ((165:ℕ):ℝ) ≤ log N;norm_num;exact h165)
      (by change log N < ((170:ℕ):ℝ);norm_num;exact h170)
  rcases lt_or_ge (log N) 180 with h180|h180
  · exact claim_book (N:=N) DeepExtend170.verified he (adequate_low (by decide +kernel)) (by intro _;linarith only [hl])
      (by change ((170:ℕ):ℝ) ≤ log N;norm_num;exact h170)
      (by change log N < ((180:ℕ):ℝ);norm_num;exact h180)
  exact Core.effective_180 N he h180
end Deep
namespace Inset
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_150 (N : ℕ) (he : Even N) (hl : 150 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 152 with h152|h152
  · exact claim_book (N:=N) InsetExtend150.verified he (adequate_low (by decide +kernel))
      (by change ((150:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((152:ℕ):ℝ);norm_num;exact h152)
  rcases lt_or_ge (log N) 155 with h155|h155
  · exact claim_book (N:=N) InsetExtend152.verified he (adequate_low (by decide +kernel))
      (by change ((152:ℕ):ℝ) ≤ log N;norm_num;exact h152)
      (by change log N < ((155:ℕ):ℝ);norm_num;exact h155)
  rcases lt_or_ge (log N) 161 with h161|h161
  · exact claim_book (N:=N) InsetExtend155.verified he (adequate_low (by decide +kernel))
      (by change ((155:ℕ):ℝ) ≤ log N;norm_num;exact h155)
      (by change log N < ((161:ℕ):ℝ);norm_num;exact h161)
  exact Deep.effective_161 N he h161
end Inset
namespace Finer
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_136 (N : ℕ) (he : Even N) (hl : 136 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 138 with h138|h138
  · exact claim_book (N:=N) FinerExtend136.verified he (adequate_low (by decide +kernel))
      (by change ((136:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((138:ℕ):ℝ);norm_num;exact h138)
  rcases lt_or_ge (log N) 141 with h141|h141
  · exact claim_book (N:=N) FinerExtend138.verified he (adequate_low (by decide +kernel))
      (by change ((138:ℕ):ℝ) ≤ log N;norm_num;exact h138)
      (by change log N < ((141:ℕ):ℝ);norm_num;exact h141)
  rcases lt_or_ge (log N) 142 with h142|h142
  · exact claim_book (N:=N) FinerExtend141.verified he (adequate_low (by decide +kernel))
      (by change ((141:ℕ):ℝ) ≤ log N;norm_num;exact h141)
      (by change log N < ((142:ℕ):ℝ);norm_num;exact h142)
  rcases lt_or_ge (log N) 143 with h143|h143
  · exact claim_book (N:=N) FinerExtend142.verified he (adequate_low (by decide +kernel))
      (by change ((142:ℕ):ℝ) ≤ log N;norm_num;exact h142)
      (by change log N < ((143:ℕ):ℝ);norm_num;exact h143)
  rcases lt_or_ge (log N) 144 with h144|h144
  · exact claim_book (N:=N) FinerExtend143.verified he (adequate_low (by decide +kernel))
      (by change ((143:ℕ):ℝ) ≤ log N;norm_num;exact h143)
      (by change log N < ((144:ℕ):ℝ);norm_num;exact h144)
  rcases lt_or_ge (log N) 145 with h145|h145
  · exact claim_book (N:=N) FinerExtend144.verified he (adequate_low (by decide +kernel))
      (by change ((144:ℕ):ℝ) ≤ log N;norm_num;exact h144)
      (by change log N < ((145:ℕ):ℝ);norm_num;exact h145)
  rcases lt_or_ge (log N) 146 with h146|h146
  · exact claim_book (N:=N) FinerExtend145.verified he (adequate_low (by decide +kernel))
      (by change ((145:ℕ):ℝ) ≤ log N;norm_num;exact h145)
      (by change log N < ((146:ℕ):ℝ);norm_num;exact h146)
  rcases lt_or_ge (log N) 150 with h150|h150
  · exact claim_book (N:=N) FinerExtend146.verified he (adequate_low (by decide +kernel))
      (by change ((146:ℕ):ℝ) ≤ log N;norm_num;exact h146)
      (by change log N < ((150:ℕ):ℝ);norm_num;exact h150)
  exact Inset.effective_150 N he h150
end Finer
namespace Triad
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_119 (N : ℕ) (he : Even N) (hl : 119 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 120 with h120|h120
  · exact claim_book (N:=N) TriadExtend119.verified he (adequate_low (by decide +kernel))
      (by change ((119:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((120:ℕ):ℝ);norm_num;exact h120)
  rcases lt_or_ge (log N) 121 with h121|h121
  · exact claim_book (N:=N) TriadExtend120.verified he (adequate_low (by decide +kernel))
      (by change ((120:ℕ):ℝ) ≤ log N;norm_num;exact h120)
      (by change log N < ((121:ℕ):ℝ);norm_num;exact h121)
  rcases lt_or_ge (log N) 122 with h122|h122
  · exact claim_book (N:=N) TriadExtend121.verified he (adequate_low (by decide +kernel))
      (by change ((121:ℕ):ℝ) ≤ log N;norm_num;exact h121)
      (by change log N < ((122:ℕ):ℝ);norm_num;exact h122)
  rcases lt_or_ge (log N) 124 with h124|h124
  · exact claim_book (N:=N) TriadExtend122.verified he (adequate_low (by decide +kernel))
      (by change ((122:ℕ):ℝ) ≤ log N;norm_num;exact h122)
      (by change log N < ((124:ℕ):ℝ);norm_num;exact h124)
  rcases lt_or_ge (log N) 126 with h126|h126
  · exact claim_book (N:=N) TriadExtend124.verified he (adequate_low (by decide +kernel))
      (by change ((124:ℕ):ℝ) ≤ log N;norm_num;exact h124)
      (by change log N < ((126:ℕ):ℝ);norm_num;exact h126)
  rcases lt_or_ge (log N) 129 with h129|h129
  · exact claim_book (N:=N) TriadExtend126.verified he (adequate_low (by decide +kernel))
      (by change ((126:ℕ):ℝ) ≤ log N;norm_num;exact h126)
      (by change log N < ((129:ℕ):ℝ);norm_num;exact h129)
  rcases lt_or_ge (log N) 132 with h132|h132
  · exact claim_book (N:=N) TriadExtend129.verified he (adequate_low (by decide +kernel))
      (by change ((129:ℕ):ℝ) ≤ log N;norm_num;exact h129)
      (by change log N < ((132:ℕ):ℝ);norm_num;exact h132)
  rcases lt_or_ge (log N) 136 with h136|h136
  · exact claim_book (N:=N) TriadExtend132.verified he (adequate_low (by decide +kernel))
      (by change ((132:ℕ):ℝ) ≤ log N;norm_num;exact h132)
      (by change log N < ((136:ℕ):ℝ);norm_num;exact h136)
  exact Finer.effective_136 N he h136
end Triad
namespace RootCell
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_117 (N : ℕ) (he : Even N) (hl : 117 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 118 with h118|h118
  · exact claim_book (N:=N) RootCellExtend117.verified he (adequate_low (by decide +kernel))
      (by change ((117:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((118:ℕ):ℝ);norm_num;exact h118)
  rcases lt_or_ge (log N) 119 with h119|h119
  · exact claim_book (N:=N) RootCellExtend118.verified he (adequate_low (by decide +kernel))
      (by change ((118:ℕ):ℝ) ≤ log N;norm_num;exact h118)
      (by change log N < ((119:ℕ):ℝ);norm_num;exact h119)
  exact Triad.effective_119 N he h119
end RootCell
namespace FiveCell
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_112 (N : ℕ) (he : Even N) (hl : 112 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 113 with h113|h113
  · exact claim_book (N:=N) FiveCellExtend112.verified he (adequate_low (by decide +kernel))
      (by change ((112:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((113:ℕ):ℝ);norm_num;exact h113)
  rcases lt_or_ge (log N) 114 with h114|h114
  · exact claim_book (N:=N) FiveCellExtend113.verified he (adequate_low (by decide +kernel))
      (by change ((113:ℕ):ℝ) ≤ log N;norm_num;exact h113)
      (by change log N < ((114:ℕ):ℝ);norm_num;exact h114)
  rcases lt_or_ge (log N) 115 with h115|h115
  · exact claim_book (N:=N) FiveCellExtend114.verified he (adequate_low (by decide +kernel))
      (by change ((114:ℕ):ℝ) ≤ log N;norm_num;exact h114)
      (by change log N < ((115:ℕ):ℝ);norm_num;exact h115)
  rcases lt_or_ge (log N) 116 with h116|h116
  · exact claim_book (N:=N) FiveCellExtend115.verified he (adequate_low (by decide +kernel))
      (by change ((115:ℕ):ℝ) ≤ log N;norm_num;exact h115)
      (by change log N < ((116:ℕ):ℝ);norm_num;exact h116)
  rcases lt_or_ge (log N) 117 with h117|h117
  · exact claim_book (N:=N) FiveCellExtend116.verified he (adequate_low (by decide +kernel))
      (by change ((116:ℕ):ℝ) ≤ log N;norm_num;exact h116)
      (by change log N < ((117:ℕ):ℝ);norm_num;exact h117)
  exact RootCell.effective_117 N he h117
end FiveCell
namespace TwelveCell
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_109 (N : ℕ) (he : Even N) (hl : 109 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 110 with h110|h110
  · exact claim_book (N:=N) CutKernelTwelveCellExtend109.verified he (adequate_low (by decide +kernel))
      (by change ((109:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((110:ℕ):ℝ);norm_num;exact h110)
  rcases lt_or_ge (log N) 111 with h111|h111
  · exact claim_book (N:=N) CutKernelTwelveCellExtend110.verified he (adequate_low (by decide +kernel))
      (by change ((110:ℕ):ℝ) ≤ log N;norm_num;exact h110)
      (by change log N < ((111:ℕ):ℝ);norm_num;exact h111)
  rcases lt_or_ge (log N) 112 with h112|h112
  · exact claim_book (N:=N) CutKernelTwelveCellExtend111.verified he (adequate_low (by decide +kernel))
      (by change ((111:ℕ):ℝ) ≤ log N;norm_num;exact h111)
      (by change log N < ((112:ℕ):ℝ);norm_num;exact h112)
  exact FiveCell.effective_112 N he h112
end TwelveCell
namespace Focus
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_107 (N : ℕ) (he : Even N) (hl : 107 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 108 with h108|h108
  · exact claim_book (N:=N) CutKernelFocusExtend107.verified he (adequate_low (by decide +kernel))
      (by change ((107:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((108:ℕ):ℝ);norm_num;exact h108)
  rcases lt_or_ge (log N) 109 with h109|h109
  · exact claim_book (N:=N) CutKernelFocusExtend108.verified he (adequate_low (by decide +kernel))
      (by change ((108:ℕ):ℝ) ≤ log N;norm_num;exact h108)
      (by change log N < ((109:ℕ):ℝ);norm_num;exact h109)
  exact TwelveCell.effective_109 N he h109
end Focus
namespace Slim
namespace CutKernelSlimExtend106
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨106,107,32,1713,1165486547567208,5760103923406866,5350,256,5093250620484969,184619755328⟩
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
def p167:CPX p:=by
 have h:=prep p160 7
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
def block0:=openRows 16 13568 0xbc22000bc22000bc22000bc22000b822000bc22000bc22000bc22000b422000b822000bc22000bc22000bc22000bc22000b822000b8220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 320 544 false block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 320 544 false table = true :=
  b0.entire p167.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end CutKernelSlimExtend106
section
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_106 (N : ℕ) (he : Even N) (hl : 106 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 107 with h107|h107
  · exact claim_book (N:=N) CutKernelSlimExtend106.verified he
      (fun b => adequate_low (by cases b <;> decide +kernel))
      (by change ((106:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((107:ℕ):ℝ);norm_num;exact h107)
  exact Focus.effective_107 N he h107
end
end Slim
namespace Cent
namespace CutKernelCentExtend105
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨105,106,32,1697,1156929708275204,5728578726015273,5303,256,5079293751678964,202369494723⟩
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
def p165:CPX p:=by
 have h:=prep p160 5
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
def block0:=openRows 16 13440 0xc022000c022000c022000c022000bc22000c022000c022000c022000c022000c022000bc22000c022000c022000c022000c022000c0220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 318 544 0 block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 318 544 0 table = true :=
  b0.entire p165.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end CutKernelCentExtend105
section
open Real
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem effective_105 (N : ℕ) (he : Even N) (hl : 105 ≤ log N) :
    (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ) := by
  rcases lt_or_ge (log N) 106 with h106|h106
  · exact claim_book (N:=N) CutKernelCentExtend105.verified he
      (adequate_low (by decide +kernel))
      (by change ((105:ℕ):ℝ) ≤ log N;norm_num;exact hl)
      (by change log N < ((106:ℕ):ℝ);norm_num;exact h106)
  exact Slim.effective_106 N he h106
end
end Cent
end Reciprocal.S09
end SignedReflection
end
