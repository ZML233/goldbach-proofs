import Conjectures.Goldbach.ZwsAllSpectral.High102P20

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09
namespace Tilt
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def ratioFee (_b : ℕ) : ℝ := 0.99972
def scaler (_b : ℕ) (N : ℕ) (c : Cell) := scaleLow N c
def normal (z : OpeningGroup) : OpeningGroup := { z with G := z.G-824, b := 6*z.b }
def priceCode (b : ℕ) (_H : ℕ) := ChenTent.Late.Edge104.priceCode b
def feeAt (b : ℕ) (H : ℕ) : ℝ := priceCode b H / 100000
def allowance (_b : ℕ) : ℝ := 1.268
lemma feeAt_pos (b H : ℕ) : 0.20 ≤ feeAt b H := ChenTent.Late.Edge104.feeAt_pos b
lemma fee_pos (b : ℕ) (H : ℕ) : 0 < feeAt b H := lt_of_lt_of_le (by norm_num) (feeAt_pos b H)
variable {b : ℕ}
structure Scene (b : ℕ) (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 104 ≤ log N
  limited : log N ≤ 105
  top : c.b = log N
  width : c.h = 1/96
  start : 282/3000 * log N ≤ c.Z
  stop : c.Z ≤ 0.09496 * log N
  zmin : 9.875 ≤ c.Z
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.126 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
  above : 17 ≤ ξ
  level : c.Z = 9.875
  exactCut : ChenTent.Late.Edge104.credit b*c.Z ≤ c.Z-ChenTent.Medium.edge (log N) 15
namespace Scene
variable (d : Scene b N c ξ)
include d
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ allowance b := by
  have hu : log N / 3 ≤ c.Y := by linarith only [d.floor,d.width]
  unfold allowance
  apply ChenTent.Late.Edge99.short_mass_at G c d.top (by linarith only [d.large]) d.zmin
    d.start hu (by norm_num) (by norm_num)
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num :
    (0:ℝ) ≤ 1.268 - 0.002) 11)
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
    exact ChenTent.Late.Edge104.edge_price G d.large d.limited c d.top hz b d.exactCut d.floor
  · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
end Scene
end
section
variable {b : ℕ}
section
def ratioCode (_b : ℕ) : ℕ := 99972
lemma m_repr (b : ℕ) (H : ℕ) : (priceCode b H:ℝ) = feeAt b H * 100000 := by
  unfold feeAt; ring
lemma ratio_repr (b : ℕ) : (ratioCode b:ℝ) = ratioFee b * 100000 := by
  norm_num [ratioFee,ratioCode]
def discount (_b : ℕ) : ℝ := 0.997261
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
  apply (mul_le_mul_of_nonneg_left (S09.scale_first G c d.level hξ hm ha N)
    (discount_nonneg b)).trans
  norm_num [discount,ratioFee]
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [hp]
def Adequate (b : ℕ) (_N : ℕ) (z : OpeningGroup) : Prop :=
  val z.m ≤ feeAt b z.H ∧ allowance b ≤ val z.W ∧ 99 ≤ z.H
theorem adequate_low (hn : 100000*z.m ≤ 25295*S ∧ 1268*S ≤ 1000*z.W ∧ 99 ≤ z.H)
    (b : ℕ) : Adequate b N z := by
  have hh := hn.1.trans (Nat.mul_le_mul_right S (ChenTent.Late.Edge104.floor_code b))
  have he : (100000:ℝ)*z.m ≤ priceCode b z.H*S := by unfold priceCode; exact_mod_cast hh
  have hw : (1268:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hn.2.1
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
  refine Central3.Plan.narrow34 G G.complete (by linarith only [hL]) (d.top.le.trans (hu.trans e.hi))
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
def limitCost (_strong : ℕ) : ℕ := 9930700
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
  have hv : 0.740841 ≤ V N c.z * c.Z := by
    rw [mul_comm]
    exact (show 0.740841 ≤ Ratio.value c.Z by rw [d.level]; exact Ratio.first_precise).trans
      (mul_le_mul_of_nonneg_left (Grid.v_le_V hz N) (by linarith only [hz]))
  have hv' : 0.740841 ≤ V N c.z * (0.09496*log N) :=
    hv.trans (mul_le_mul_of_nonneg_left d.stop (V_pos _ _).le)
  have h₀ := mul_le_mul_of_nonneg_left
    (show log N-0.6931 ≤ 0.9934 * log N by linarith only [d.limited])
    (Nat.cast_nonneg (α:=ℝ) (ChenMiddle.count N))
  have h₁ : (1-(limitCost b:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*0.9934*log N/3) := by linarith only [h,h₀]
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
  decide (z.K ∣ 32 ∧ 1268*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) &&
  (normal z).valid && z.valid && (certificate5 z) && TFlex.verified z (height z) &&
  TFlex.accept z (height z) (depth z) L && Central5.accept z true (depth z) R
def shape (b : ℕ) (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 104*128 ≤ r.lo ∧ r.hi ≤ 105*128 ∧ 282*r.hi ≤ 3000*r.iz ∧ 100000*r.iz ≤ 9496*r.lo ∧
      r.hi+4 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 63*r.hi*z.K ≤ 500*128*t ∧ 5*128*t ≤ r.lo*z.K ∧
      17*z.K ≤ t ∧ r.iz = 1264 ∧ 3000*(min b 9500)*r.iz+282*1000000*r.hi ≤ 3000*1000000*r.iz)
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : ℕ) :=
  paid (TFlex.minus r z (height z)) (TFlex.debit r z (height z)) (tr z (r.k z) t) r.iz z.K t z.H b
def pick (r : Row) (_b : ℕ) := 1000000*(3000*r.iz-282*r.hi)/(3000*r.iz)
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : ℕ) (it : Item) :=
  Central3.chkAux it.1 (normal z) && Tilt.shape (pick it.1 b) z it.1 it.2 L R &&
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
  Central3.chkAux r (normal z) && Tilt.shape (pick r b) z r t L R &&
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
    (hs : decide (z.K ∣ 32 ∧ 1268*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) = true)
    (hn : (normal z).valid = true) (hv : z.valid = true) (hc : (certificate5 z) = true) (hc' : TFlex.verified z (height z) = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hs,hn⟩,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
section
variable {L R : ℕ} {b : ℕ}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma scene_of_shape (e : Central3.Entry r (normal z)) (hs : Tilt.shape b z r t L R = true)
    (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128) :
    ∃ c, Scene b N c ((t:ℝ)/z.K) ∧ c.Z = (r.iz:ℝ)/128 ∧ c.Y = (r.iy:ℝ)/128 := by
  unfold Tilt.shape at hs
  obtain ⟨_,_,_,_,_,ha,hlim,hz,hz₂,hy,hY,hx,hX,htop,hlev,hcredit⟩ := of_decide_eq_true hs
  have ha' : (104:ℝ)*128 ≤ r.lo := by exact_mod_cast ha
  have hlim' : (r.hi:ℝ) ≤ 105*128 := by exact_mod_cast hlim
  have hz' : (282:ℝ)*r.hi ≤ 3000*r.iz := by exact_mod_cast hz
  have hz₂' : (100000:ℝ)*r.iz ≤ 9496*r.lo := by exact_mod_cast hz₂
  have hy' : (r.hi:ℝ)+4 ≤ 3*r.iy := by exact_mod_cast hy
  have hY' : (20:ℝ)*r.iy ≤ 7*r.lo := by exact_mod_cast hY
  have hx' : (63:ℝ)*r.hi*z.K ≤ 500*128*t := by exact_mod_cast hx
  have hX' : (5:ℝ)*128*t ≤ (r.lo:ℝ)*z.K := by exact_mod_cast hX
  unfold Row.left at hl
  have hL : 104 ≤ log N := by linarith only [ha',hl]
  have hk : (0:ℝ) < z.K := Nat.cast_pos.mpr e.hk
  let c : Cell := ⟨(r.iz:ℝ)/128,(r.iy:ℝ)/128,log N,1/96,by norm_num,by linarith only [hL],
    by linarith only [hl,hu,e.zmax,hy',hL]⟩
  refine ⟨c,⟨hL,by linarith only [hlim',hu],rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · change 282/3000 * log N ≤ (r.iz:ℝ)/128; linarith only [hz',hu]
  · change (r.iz:ℝ)/128 ≤ 0.09496 * log N; linarith only [hl,hz₂']
  · exact e.zmin
  · change log N / 3 ≤ (r.iy:ℝ)/128 - 1/96; linarith only [hy',hu]
  · change (r.iy:ℝ)/128 ≤ 0.35 * log N; linarith only [hY',hl]
  · rw [le_div_iff₀ hk]; linarith only [hx',mul_le_mul_of_nonneg_right hu hk.le]
  · rw [div_le_iff₀ hk]; linarith only [hX',mul_le_mul_of_nonneg_right hl hk.le]
  · rw [le_div_iff₀ hk]
    exact_mod_cast htop
  · change ((r.iz:ℝ)/128) = 9.875
    rw [hlev]
    norm_num
  · have he : (3000:ℝ)*(↑(min b 9500):ℝ)*r.iz+282*1000000*r.hi ≤
        3000*1000000*r.iz := by exact_mod_cast hcredit
    change ((↑(min b 9500):ℝ)/1000000)*((r.iz:ℝ)/128) ≤
      (r.iz:ℝ)/128-ChenTent.Medium.edge (log N) 15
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
    z.K ∣ 32 ∧ 1.268 ≤ val z.W ∧ z.d = 256 ∧ 0 < z.H := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hk,hw,hd,hm⟩ := h.1.1.1.1.1.1
  have hw' : (1268:ℝ)*S ≤ 1000*z.W := by exact_mod_cast hw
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
end Tilt
namespace Gate
open Real Targets Finset Clock SpectralChen.Intervals.Rows.Ordered SpectralChen.Resolvent
set_option maxHeartbeats 5000000 in
private def witnesses300 : List ℕ := [
1,3,5,1,3,1,1,3,61,79,3,7,5,3,19,11,3,5,7,3,31,17,3,1,59,3,11,5,3,1,37,3,5,19,3,1,1,3,13,7,3,23,5,3,1,1,3,5,
11,3,1,13,3,7,1,3,1,5,3,11,7,3,5,107,3,89,1,3,43,61,3,19,5,3,7,103,3,5,1,3,29,7,3,59,1,3,1,5,3,17,13,3,5,41,3,7,
1,3,1,67,3,1,5,3,37,1,3,5,71,3,23,43,3,31,11,3,7,5,3,1,1,3,5,7,3,11,83,3,19,13,3,1,5,3,41,1,3,5,29,3,17,37,3,1,
7,3,1,5,3,1,1,3,5,1,3,13,23,3,7,1,3,1,5,3,73,7,3,5,13,3,107,1,3,1,17,3,1,5,3,7,11,3,5,1,3,19,7,3,101,1,3,11,
5,3,13,1,3,5,1,3,7,59,3,1,19,3,31,5,3,83,1,3,5,11,3,37,41,3,1,1,3,7,5,3,11,17,3,5,7,3,1,47,3,13,1,3,1,5,3,1,
43,3,5,89,3,1,11,3,23,7,3,1,5,3,29,1,3,5,1,3,59,19,3,7,1,3,1,5,3,1,7,3,5,1,3,1,17,3,47,11,3,103,5,3,7,13,3,5,
1,3,11,7,3,17,23,3,1,5,3,19,67,3,5,53,3,7,1,3,1,1,3,13,5,3,1,1,3,5,19,3,1,71,3,11,13,3,7,5,3,1,31,3,5,7,3,1,
1,3,1,41,3,29,5,3,17,11,3,5,1,3,13,1,3,1,7,3,11,5,3,1,1,3,5,13,3,1,1,3,7,43,3,1,5,3,61,7,3,5,11,3,41,1,3,73,
103,3,23,5,3,7,101,3,5,1,3,17,7,3,1,29,3,1,5,3,79,1,3,5,1,3,7,11,3,19,97,3,1,5,3,47,1,3,5,31,3,1,1,3,13,17,3,7,
5,3,67,61,3,5,7,3,1,13,3,1,11,3,17,5,3,1,1,3,5,1,3,11,73,3,83,7,3,1,5,3,1,1,3,5,1,3,19,1,3,7,37,3,1,5,3,1,
7,3,5,79,3,31,29,3,11,19,3,101,5,3,7,1,3,5,43,3,1,7,3,41,1,3,13,5,3,1,11,3,5,47,3,7,31,3,1,13,3,11,5,3,23,1,3,5,
1,3,1,17,3,1,71,3,7,5,3,1,1,3,5,7,3,13,19,3,17,1,3,1,5,3,11,59,3,5,13,3,47,1,3,1,7,3,1,5,3,1,23,3,5,29,3,1,
11,3,7,1,3,1,5,3,13,7,3,5,1,3,103,1,3,23,1,3,1,5,3,7,1,3,5,19,3,71,7,3,97,11,3,1,5,3,59,1,3,5,61,3,7,53,3,13,
83,3,41,5,3,1,1,3,5,17,3,67,13,3,1,23,3,7,5,3,1,1,3,5,7,3,17,1,3,11,47,3,1,5,3,37,19,3,5,1,3,1,1,3,1,7,3,31,
5,3,53,11,3,5,1,3,1,1,3,7,17,3,11,5,3,29,7,3,5,101,3,1,37,3,19,1,3,13,5,3,7,97,3,5,11,3,1,7,3,43,13,3,1,5,3,11,
79,3,5,1,3,7,1,3,1,1,3,23,5,3,1,17,3,5,1,3,13,11,3,1,1,3,7,5,3,41,1,3,5,7,3,19,43,3,1,1,3,1,5,3,31,1,3,5,
1,3,37,1,3,1,7,3,29,5,3,13,53,3,5,1,3,11,17,3,7,1,3,59,5,3,101,7,3,5,1,3,23,61,3,17,1,3,1,5,3,7,1,3,5,1,3,1,
7,3,11,1,3,73,5,3,1,1,3,5,1,3,7,13,3,53,29,3,67,5,3,1,11,3,5,1,3,1,23,3,1,1,3,7,5,3,17,1,3,5,7,3,1,1,3,29,
1,3,89,5,3,19,13,3,5,11,3,1,1,3,79,7,3,37,5,3,11,43,3,5,17,3,1,1,3,7,73,3,13,5,3,97,7,3,5,67,3,17,11,3,1,13,3,1,
5,3,7,23,3,5,37,3,1,7,3,61,1,3,19,5,3,1,1,3,5,1,3,7,47,3,23,11,3,1,5,3,1,19,3,5,13,3,11,1,3,1,41,3,7,5,3,1,
71,3,5,7,3,1,1,3,59,1,3,43,5,3,13,1,3,5,1,3,1,31,3,11,7,3,1,5,3,1,17,3,5,1,3,41,97,3,7,1,3,1,5,3,1,7,3,5,
29,3,1,1,3,13,43,3,11,5,3,7,1,3,5,1,3,1,7,3,1,37,3,71,5,3,1,1,3,5,11,3,7,17,3,31,89,3,1,5,3,11,1,3,5,23,3,1,
1,3,17,19,3,7,5,3,1,13,3,5,7,3,1,11,3,1,31,3,23,5,3,1,1,3,5,1,3,1,59,3,1,7,3,13,5,3,1,29,3,5,53,3,43,1,3,7,
11,3,61,5,3,17,7,3,5,73,3,11,19,3,41,1,3,1,5,3,7,1,3,5,1,3,13,7,3,89,1,3,31,5,3,1,37,3,5,13,3,7,1,3,11,1,3,53,
5,3,19,1,3,5,1,3,17,1,3,1,1,3,7,5,3,13,11,3,5,7,3,1,1,3,1,1,3,11,5,3,1,1,3,5,1,3,97,23,3,1,7,3,1,5,3,1,
41,3,5,11,3,83,1,3,7,1,3,17,5,3,11,7,3,5,47,3,1,13,3,1,1,3,1,5,3,7,19,3,5,1,3,1,7,3,67,1,3,41,5,3,71,17,3,5,
1,3,7,37,3,1,1,3,1,5,3,73,13,3,5,59,3,47,1,3,19,11,3,7,5,3,1,1,3,5,7,3,11,1,3,23,1,3,13,5,3,61,1,3,5,1,3,1,
17,3,29,7,3,1,5,3,1,67,3,5,1,3,53,89,3,7,1,3,1,5,3,1,7,3,5,41,3,13,1,3,1,23,3,1,5,3,7,11,3,5,13,3,1,7,3,1,
19,3,11,5,3,1,61,3,5,31,3,7,29,3,43,47,3,1,5,3,13,1,3,5,11,3,1,83,3,1,1,3,7,5,3,11,1,3,5,7,3,29,71,3,1,1,3,1,
5,3,1,1,3,5,17,3,89,11,3,13,7,3,47,5,3,1,1,3,5,1,3,17,13,3,7,1,3,23,5,3,1,7,3,5,1,3,1,79,3,1,11,3,37,5,3,7,
59,3,5,29,3,11,7,3,1,17,3,1,5,3,83,13,3,5,19,3,7,1,3,1,1,3,17,5,3,53,1,3,5,37,3,1,1,3,11,1,3,7,5,3,1,1,3,5,
7,3,23,1,3,1,13,3,19,5,3,59,11,3,5,1,3,1,67,3,31,7,3,11,5,3,1,19,3,5,1,3,13,1,3,7,1,3,1,5,3,1,7,3,5,11,3,1,
23,3,1,31,3,1,5,3,7,1,3,5,1,3,1,7,3,19,1,3,1,5,3,13,1,3,5,1,3,7,11,3,17,41,3,1,5,3,1,53,3,5,89,3,1,1,3,1,
37,3,7,5,3,79,1,3,5,7,3,1,1,3,13,11,3,31,5,3,1,23,3,5,1,3,11,13,3,1,7,3,43,5,3,17,83,3,5,1,3,1,1,3,7,19,3,1,
5,3,1,7,3,5,1,3,67,47,3,11,1,3,29,5,3,7,13,3,5,17,3,61,7,3,37,43,3,1,5,3,1,11,3,5,79,3,7,1,3,1,23,3,11,5,3,1,
1,3,5,1,3,1,19,3,47,13,3,7,5,3,31,37,3,5,7,3,1,1,3,83,17,3,1,5,3,11,1,3,5,1,3,13,61,3,1,7,3,17,5,3,19,31,3,5,
13,3,1,11,3,7,53,3,1,5,3,1,7,3,5,19,3,43,1,3,1,1,3,1,5,3,7,17,3,5,1,3,1,7,3,1,11,3,23,5,3,37,73,3,5,1,3,7,
1,3,1,1,3,19,5,3,1,1,3,5,43,3,1,29,3,13,59,3,7,5,3,1,19,3,5,7,3,1,13,3,11,1,3,1,5,3,1,41,3,5,31,3,29,1,3,17,
7,3,79,5,3,47,11,3,5,1,3,23,1,3,7,1,3,11,5,3,1,7,3,5,1,3,1,1,3,59,1,3,41,5,3,7,1,3,5,11,3,1,7,3,1,83,3,13,
5,3,11,1,3,5,29,3,7,23,3,71,13,3,1,5,3,1,1,3,5,53,3,19,11,3,1,61,3,7,5,3,23,79,3,5,7,3,13,31,3,1,19,3,73,5,3,1,
1,3,5,13,3,17,1,3,1,7,3,1,5,3,89,1,3,5,41,3,11,1,3,7,1,3,53,5,3,13,7,3,5,1,3,1,1,3,1,17,3,1,5,3,7,29,3,5,
1,3,47,7,3,11,1,3,17,5,3,41,1,3,5,1,3,7,1,3,13,73,3,37,5,3,29,11,3,5,1,3,1,13,3,43,31,3,7,5,3,19,17,3,5,7,3,1,
1,3,1,23,3,61,5,3,1,71,3,5,11,3,59,1,3,1,7,3,1,5,3,11,13,3,5,1,3,1,43,3,7,1,3,1,5,3,1,7,3,5,1,3,1,11,3,79,
47,3,13,5,3,7,1,3,5,1,3,1,7,3,17,13,3,29,5,3,1,19,3,5,23,3,7,1,3,1,11,3,71,5,3,1,1,3,5,1,3,11,1,3,1,67,3,7,
5,3,1,1,3,5,7,3,1,1,3,19,1,3,1,5,3,17,1,3,5,1,3,73,1,3,11,7,3,1,5,3,13,1,3,5,59,3,1,1,3,7,1,3,1,5,3,31,
7,3,5,17,3,1,1,3,29,1,3,11,5,3,7,43,3,5,1,3,17,7,3,13,41,3,1,5,3,1,31,3,5,11,3,7,13,3,1,19,3,83,5,3,11,47,3,5,
73,3,1,53,3,37,17,3,7,5,3,1,1,3,5,7,3,41,11,3,1,1,3,17,5,3,1,13,3,5,71,3,1,1,3,67,7,3,1,5,3,23,37,3,5,1,3,29,
19,3,7,11,3,13,5,3,53,7,3,5,1,3,11,1,3,1,13,3,1,5,3,7,1,3,5,31,3,1,7,3,1,1,3,1,5,3,19,23,3,5,1,3,7,1,3,11,
43,3,1,5,3,71,67,3,5,13,3,1,17,3,23,1,3,7,5,3,37,11,3,5,7,3,1,1,3,17,1,3,11,5,3,13,1,3,5,1,3,31,47,3,41,7,3,19,
5,3,73,1,3,5,11,3,1,37,3,7,23,3,1,5,3,11,7,3,5,1,3,1,31,3,13,79,3,1,5,3,7,1,3,5,1,3,43,7,3,47,1,3,1,5,3,1,
29,3,5,1,3,7,1,3,19,1,3,1,5,3,1,1,3,5,17,3,1,1,3,53,11,3,7,5,3,29,13,3,5,7,3,11,1,3,31,1,3,1,5,3,67,1,3,5,
61,3,83,71,3,1,7,3,13,5,3,1,1,3,5,1,3,19,1,3,7,13,3,41,5,3,1,7,3,5,1,3,1,1,3,1,19,3,17,5,3,7,11,3,5,1,3,13,
7,3,1,1,3,11,5,3,1,1,3,5,13,3,7,67,3,1,1,3,29,5,3,43,17,3,5,11,3,23,1,3,1,53,3,7,5,3,11,1,3,5,7,3,1,19,3,1,
1,3,37,5,3,1,1,3,5,41,3,1,11,3,1,7,3,59,5,3,1,1,3,5,1,3,61,17,3,7,29,3,1,5,3,19,7,3,5,37,3,1,13,3,17,11,3,1,
5,3,7,1,3,5,19,3,11,7,3,29,1,3,1,5,3,1,1,3,5,1,3,7,79,3,1,1,3,1,5,3,31,13,3,5,47,3,1,61,3,11,1,3,7,5,3,17,
23,3,5,7,3,67,73,3,43,1,3,13,5,3,1,11,3,5,1,3,1,29,3,23,7,3,11,5,3,1,1,3,5,17,3,47,41,3,7,59,3,1,5,3,1,7,3,5,
11,3,13,43,3,19,37,3,1,5,3,7,1,3,5,13,3,1,7,3,1,23,3,1,5,3,1,1,3,5,1,3,7,11,3,1,17,3,1,5,3,13,1,3,5,1,3,71,
1,3,59,1,3,7,5,3,1,1,3,5,7,3,19,1,3,61,11,3,1,5,3,1,1,3,5,1,3,11,1,3,13,7,3,1,5,3,79,17,3,5,23,3,1,13,3,7,
1,3,1,5,3,1,7,3,5,1,3,1,1,3,11,41,3,23,5,3,7,37,3,5,1,3,31,7,3,1,61,3,47,5,3,1,11,3,5,1,3,7,17,3,1,1,3,11,
5,3,1,29,3,5,1,3,41,31,3,17,1,3,7,5,3,1,1,3,5,7,3,1,59,3,1,13,3,1,5,3,11,73,3,5,1,3,23,1,3,1,7,3,1,5,3,37,
1,3,5,19,3,13,11,3,7,1,3,1,5,3,17,7,3,5,13,3,53,1,3,31,1,3,43,5,3,7,47,3,5,67,3,59,7,3,1,11,3,19,5,3,13,1,3,5,
17,3,7,1,3,1,31,3,61,5,3,23,19,3,5,1,3,17,1,3,71,43,3,7,5,3,1,1,3,5,7,3,1,1,3,11,1,3,1,5,3,1,1,3,5,1,3,1,
13,3,19,7,3,1,5,3,1,11,3,5,1,3,37,1,3,7,1,3,11,5,3,1,7,3,5,1,3,1,53,3,23,29,3,73,5,3,7,13,3,5,11,3,1,7,3,1,
1,3,1,5,3,11,17,3,5,59,3,7,1,3,29,1,3,13,5,3,1,41,3,5,1,3,1,11,3,1,13,3,7,5,3,53,1,3,5,7,3,1,1,3,1,1,3,1,
5,3,1,1,3,5,43,3,13,17,3,1,7,3,41,5,3,31,71,3,5,13,3,11,29,3,7,1,3,37,5,3,1,7,3,5,1,3,1,19,3,1,67,3,1,5,3,7,
31,3,5,23,3,29,7,3,11,1,3,1,5,3,1,1,3,5,37,3,7,1,3,1,1,3,23,5,3,17,11,3,5,1,3,1,1,3,13,1,3,7,5,3,43,53,3,5,
7,3,1,13,3,1,1,3,1,5,3,1,61,3,5,11,3,1,1,3,1,7,3,1,5,3,11,1,3,5,1,3,17,1,3,7,1,3,19,5,3,41,7,3,5,31,3,23,
11,3,53,1,3,1,5,3,7,19,3,5,1,3,73,7,3,1,17,3,13,5,3,47,1,3,5,1,3,7,1,3,67,11,3,17,5,3,1,1,3,5,1,3,11,23,3,19,
1,3,7,5,3,59,29,3,5,7,3,13,1,3,1,1,3,1,5,3,23,17,3,5,13,3,1,41,3,11,7,3,1,5,3,29,1,3,5,71,3,1,31,3,7,1,3,1,
5,3,13,7,3,5,1,3,19,1,3,37,53,3,11,5,3,7,23,3,5,47,3,1,7,3,1,19,3,1,5,3,1,1,3,5,11,3,7,1,3,13,1,3,1,5,3,11,
37,3,5,61,3,1,13,3,31,1,3,7,5,3,71,1,3,5,7,3,47,11,3,1,1,3,29,5,3,1,1,3,5,1,3,1,19,3,1,7,3,1,5,3,17,13,3,5,
1,3,1,1,3,7,11,3,1,5,3,1,7,3,5,1,3,11,1,3,1,1,3,13,5,3,7,1,3,5,17,3,1,7,3,1,13,3,59,5,3,67,1,3,5,19,3,7,
1,3,11,1,3,31,5,3,1,43,3,5,23,3,13,37,3,29,47,3,7,5,3,1,11,3,5,7,3,61,1,3,1,17,3,11,5,3,1,1,3,5,1,3,1,1,3,1,
7,3,17,5,3,13,19,3,5,11,3,1,67,3,7,1,3,47,5,3,11,7,3,5,1,3,1,29,3,1,1,3,53,5,3,7,17,3,5,1,3,37,7,3,13,1,3,43,
5,3,31,1,3,5,1,3,7,13,3,1,59,3,1,5,3,1,1,3,5,1,3,1,1,3,41,11,3,7,5,3,1,31,3,5,7,3,11,17,3,1,43,3,1,5,3,1,
13,3,5,1,3,19,23,3,17,7,3,1,5,3,1,47,3,5,29,3,1,1,3,7,19,3,13,5,3,23,7,3,5,1,3,1,1,3,1,13,3,1,5,3,7,11,3,5,
1,3,67,7,3,1,1,3,11,5,3,17,41,3,5,1,3,7,1,3,61,1,3,1,5,3,1,23,3,5,11,3,43,19,3,1,1,3,7,5,3,11,1,3,5,7,3,53,
1,3,23,1,3,41,5,3,13,29,3,5,1,3,17,11,3,1,7,3,1,5,3,19,1,3,5,43,3,1,1,3,7,61,3,1,5,3,29,7,3,5,19,3,31,59,3,13,
11,3,1,5,3,7,1,3,5,1,3,11,7,3,1,1,3,17,5,3,1,1,3,5,1,3,7,31,3,1,1,3,19,5,3,1,1,3,5,41,3,1,1,3,11,1,3,7,
5,3,1,13,3,5,7,3,59,53,3,47,37,3,1,5,3,43,11,3,5,23,3,1,1,3,1,7,3,11,5,3,41,1,3,5,1,3,1,1,3,7,13,3,23,5,3,1,
7,3,5,11,3,1,17,3,1,1,3,61,5,3,7,1,3,5,1,3,13,7,3,17,31,3,1,5,3,1,1,3,5,13,3,7,11,3,37,29,3,1,5,3,1,1,3,5,
1,3,19,1,3,1,1,3,7,5,3,13,1,3,5,7,3,23,41,3,29,11,3,1,5,3,17,37,3,5,59,3,11,1,3,1,7,3,31,5,3,1,1,3,5,1,3,1,
1,3,7,1,3,1,5,3,47,7,3,5,17,3,1,13,3,11,1,3,1,5,3,7,53,3,5,1,3,17,7,3,1,1,3,1,5,3,23,11,3,5,1,3,7,43,3,1,
1,3,11,5,3,37,13,3,5,1,3,29,1,3,1,17,3,7,5,3,19,1,3,5,7,3,1,1,3,53,1,3,13,5,3,11,23,3,5,19,3,1,37,3,1,7,3,1,
5,3,61,1,3,5,47,3,1,11,3,7,1,3,1,5,3,1,7,3,5,29,3,13,1,3,1,1,3,19,5,3,7,1,3,5,13,3,41,7,3,1,11,3,1,5,3,1,
19,3,5,1,3,7,1,3,1,23,3,1,5,3,13,59,3,5,1,3,37,17,3,1,1,3,7,5,3,1,43,3,5,7,3,1,1,3,11,53,3,1,5,3,1,1,3,5,
1,3,1,1,3,13,7,3,1,5,3,1,11,3,5,31,3,1,13,3,7,1,3,11,5,3,59,7,3,5,23,3,1,1,3,1,1,3,1,5,3,7,1,3,5,11,3,19,
7,3,1,47,3,23,5,3,11,13,3,5,1,3,7,1,3,41,19,3,43,5,3,1,1,3,5,17,3,31,11,3,1,1,3,7,5,3,1,1,3,5,7,3,17,1,3,1,
13,3,47,5,3,1,1,3,5,1,3,1,31,3,1,7,3,1,5,3,1,1,3,5,37,3,11,19,3,7,17,3,29,5,3,1,7,3,5,13,3,1,1,3,1,1,3,17,
5,3,7,41,3,5,53,3,1,7,3,11,1,3,1,5,3,13,1,3,5,1,3,7,23,3,31,1,3,1,5,3,1,11,3,5,19,3,1,1,3,1,29,3,7,5,3,23,
47,3,5,7,3,43,1,3,13,31,3,53,5,3,1,1,3,5,11,3,1,13,3,29,7,3,19,5,3,11,1,3,5,1,3,1,17,3,7,37,3,1,5,3,1,7,3,5,
43,3,1,11,3,17,1,3,1,5,3,7,13,3,5,1,3,1,7,3,23,1,3,31,5,3,1,1,3,5,41,3,7,29,3,19,11,3,13,5,3,1,1,3,5,1,3,11,
1,3,1,13,3,7,5,3,17,1,3,5,7,3,29,1,3,37,23,3,1,5,3,41,1,3,5,1,3,13,1,3,11,7,3,1,5,3,43,1,3,5,13,3,19,47,3,7,
1,3,1,5,3,1,7,3,5,1,3,17,1,3,1,19,3,11,5,3,7,1,3,5,29,3,53,7,3,1,1,3,1,5,3,1,1,3,5,11,3,7,1,3,47,17,3,1,
5,3,11,31,3,5,1,3,1,41,3,13,1,3,7,5,3,1,1,3,5,7,3,1,11,3,1,1,3,1,5,3,37,1,3,5,1,3,1,1,3,1,7,3,1,5,3,1,
17,3,5,1,3,1,1,3,7,11,3,1,5,3,19,7,3,5,1,3,11,37,3,43,1,3,1,5,3,7,1,3,5,19,3,23,7,3,1,1,3,13,5,3,29,1,3,5,
31,3,7,17,3,11,13,3,1,5,3,1,1,3,5,1,3,1,43,3,17,1,3,7,5,3,1,11,3,5,7,3,13,23,3,1,41,3,11,5,3,47,19,3,5,13,3,37,
1,3,1,7,3,1,5,3,23,1,3,5,11,3,31,1,3,7,1,3,1,5,3,11,7,3,5,1,3,41,1,3,19,1,3,29,5,3,7,1,3,5,1,3,1,7,3,1,
1,3,1,5,3,1,23,3,5,17,3,7,1,3,13,1,3,1,5,3,1,1,3,5,1,3,17,13,3,23,11,3,7,5,3,1,1,3,5,7,3,11,1,3,1,29,3,1,
5,3,1,43,3,5,1,3,1,1,3,31,7,3,37,5,3,1,13,3,5,1,3,1,1,3,7,23,3,17,5,3,1,7,3,5,1,3,47,1,3,1,31,3,13,5,3,7,
11,3,5,37,3,1,7,3,41,13,3,11,5,3,1,17,3,5,1,3,7,19,3,1,1,3,1,5,3,1,1,3,5,11,3,13,29,3,1,1,3,7,5,3,11,1,3,5,
7,3,1,1,3,1,1,3,31,5,3,19,1,3,5,1,3,29,11,3,1,7,3,23,5,3,13,1,3,5,19,3,1,1,3,7,43,3,1,5,3,1,7,3,5,1,3,1,
1,3,1,11,3,1,5,3,7,1,3,5,1,3,11,7,3,13,37,3,19,5,3,1,1,3,5,29,3,7,13,3,1,1,3,41,5,3,17,19,3,5,1,3,23,1,3,11,
1,3,7,5,3,31,1,3,5,7,3,1,1,3,1,1,3,1,5,3,1,11,3,5,17,3,43,1,3,19,7,3,11,5,3,1,31,3,5,1,3,17,23,3,7,1,3,13,
5,3,1,7,3,5,11,3,1,1,3,1,13,3,1,5,3,7,29,3,5,41,3,1,7,3,1,17,3,1,5,3,1,37,3,5,1,3,7,11,3,1,1,3,17,5,3,29,
1,3,5,13,3,1,1,3,1,19,3,7,5,3,41,23,3,5,7,3,1,1,3,1,11,3,1,5,3,13,17,3,5,31,3,11,1,3,23,7,3,1,5,3,1,1,3,5,
1,3,1,1,3,7,1,3,1,5,3,37,7,3,5,1,3,1,19,3,11,1,3,1,5,3,7,1,3,5,1,3,1,7,3,1,23,3,29,5,3,1,11,3,5,1,3,7,
37,3,17,1,3,11,5,3,19,1,3,5,1,3,1,1,3,1,1,3,7,5,3,1,13,3,5,7,3,1,31,3,1,1,3,1,5,3,11,1,3,5,1,3,1,1,3,1,
7,3,13,5,3,17,1,3,5,23,3,1,11,3,7,13,3,19,5,3,1,7,3,5,1,3,37,1,3,29,1,3,23,5,3,7,19,3,5,17,3,13,7,3,31,11,3,1,
5,3,1,1,3,5,13,3,7,1,3,1,1,3,1,5,3,1,1,3,5,1,3,1,1,3,19,31,3,7,5,3,13,1,3,5,7,3,1,29,3,11,17,3,1,5,3,1,
1,3,5,1,3,23,1,3,1,7,3,17,5,3,1,11,3,5,1,3,29,1,3,7,1,3,11,5,3,1,7,3,5,1,3,19,13,3,1,1,3,31,5,3,7,17,3,5,
11,3,1,7,3,1,19,3,1,5,3,11,1,3,5,1,3,7,1,3,1,1,3,1,5,3,23,13,3,5,29,3,1,11,3,1,1,3,7,5,3,1,1,3,5,7,3,1,
17,3,1,1,3,13,5,3,1,1,3,5,1,3,1,19,3,17,7,3,1,5,3,1,23,3,5,1,3,11,1,3,7,1,3,1,5,3,31,7,3,5,1,3,13,1,3,23,
1,3,1,5,3,7,1,3,5,13,3,1,7,3,11,1,3,1,5,3,17,29,3,5,19,3,7,1,3,1,1,3,1,5,3,13,11,3,5,1,3,1,1,3,1,23,3,7,
5,3,29,1,3,5,7,3,1,1,3,1,1,3,19,5,3,1,1,3,5,11,3,17,1,3,13,7,3,1,5,3,11,19,3,5,1,3,1,13,3,7,1,3,1,5,3,1,
7,3,5,1,3,1,11,3,1,17,3,1,5,3,7,1,3,5,23,3,1,7,3,19,1,3,17,5,3,1,13,3,5,1,3,7,1,3,1,11,3,23,5,3,1,1,3,5,
1,3,11,1,3,1,1,3,7,5,3,1,17,3,5,7,3,1,1,3,1,13,3,1,5,3,1,1,3,5,1,3,19,1,3,11,7,3,1,5,3,1,1,3,5,1,3,13,
1,3,7,19,3,1,5,3,1,7,3,5,13,3,23,17,3,1,1,3,11,5,3,7,1,3,5,1,3,1,7,3,17,1,3,1,5,3,13,1,3,5,11,3,7,1,3,1,
1,3,1,5,3,11,1,3,5,1,3,1,19,3,1,1,3,7,5,3,1,1,3,5,7,3,1,11,3,13,1,3,1,5,3,17,1,3,5,1,3,1,13,3,1,7,3,1,
5,3,19,1,3,5,1,3,1,1,3,7,11,3,1,5,3,1,7,3,5,17,3,11,1,3,1,1,3,1,5,3,7,13,3,5,1,3,17,7,3,1,1,3,1,5,3,1,
1,3,5,1,3,7,1,3,11,1,3,13,5,3,1,1,3,5,1,3,1,1,3,1,13,3,7,5,3,1,11,3,5,7,3,1,1,3,1,1,3,11,5,3,1,1,3,5,
1,3,13,1,3,1,7,3,1,5,3,1,1,3,5,11,3,1,1,3,7,1,3,1,5,3,11,7,3,5,1,3,1,1,3,1,1,3,1,5,3,7,1,3,5,1,3,1,
7,3,1,1,3,1,5,3,1,1,3,5,1,3,7,1,3,1,1,3,1,5,3,1,1,3,5,1,3,1,1,3,1,1,3,1,1,1]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
private lemma certificate300 : Product.run 11789 790357334 witnesses300 = true := by
  decide +kernel
theorem height300 : exp 9.375 < 11790 := by
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<2^257/11790^19)
  rw [log_div (by positivity) (by positivity), log_pow, log_pow] at h
  push_cast at h
  apply (lt_log_iff_exp_lt (by norm_num)).mp
  rw [show (2:ℝ)^257 = 2^256 * 2 from pow_succ _ _] at h
  norm_num at h
  linarith only [h,log_two_gt_d9]
theorem prod300 : 0.74096 ≤ Ratio.value 9.375 := by
  rw [Ratio.value,v_eq_W]
  let a := (P 9.375 ++ seven).toFinset
  have h := Product.sound _ (Nat.odd_iff.mpr (by decide : HMod.hMod 11789 2=1))
    (by decide : 0 < 790357334) certificate300 a (fun p h => by
      obtain ⟨hp,hp',hx⟩ := (Grid.mem_P_base (by norm_num : (4.875:ℝ) ≤ 9.375)).mp (List.mem_toFinset.mp h)
      have ht : p < 11790 := by exact_mod_cast hx.trans_lt height300
      exact ⟨hp,hp',by omega⟩)
  push_cast at h
  change 0.74096 ≤ 9.375 * W a
  linarith only [h]
end Gate
end SignedReflection.Reciprocal.S09
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open SpectralChen.Intervals.Rows (V)
open Finset Real
set_option maxHeartbeats 5000000 in
private theorem product_lower_arch {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ p ∈ S, r+1 ≤ (p:ℝ)) :
    1 - (S.card:ℝ)/r ≤ ∏ p ∈ S, (1-g p) := by
  have hr0 : 0 < r := by linarith
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hh := h p (mem_insert_self ..)
    have hl : 1/r ≥ g p := one_div_le_one_div_of_le hr0 (by linarith)
    have hu : g p ≤ 1 := hl.trans ((div_le_one hr0).mpr hr)
    have ht := ih fun q hq => h q (mem_insert_of_mem hq)
    have hn' : 0 ≤ (S.card:ℝ)/r := by positivity
    have hp : 0 ≤ g p := div_nonneg (by norm_num) (by linarith)
    rw [prod_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_div]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hu),mul_nonneg hp hn',hl]
set_option maxHeartbeats 5000000 in
theorem omitted_product_arch {m : ℕ} {S : Finset ℕ} {Z r s : ℝ}
    (hz : 8.75 ≤ Z) (hr : 1 ≤ r) (he : r+1 ≤ exp Z) (hs : 0 ≤ s) (hpay : 1 ≤ s*(1-15/r)) (hm : 0 < m) (hb : (m:ℝ) ≤ exp (15*Z))
    (hp : ∀ p ∈ S, p.Prime ∧ p ∣ m ∧ exp Z < (p:ℝ)) :
    1 ≤ s * ∏ p ∈ S, (1-g p) := by
  have hsub : S ⊆ m.primeFactors := fun p h =>
    (hp p h).1.mem_primeFactors (hp p h).2.1 hm.ne'
  have hd : (∏ p ∈ S, p) ∣ m :=
    (prod_dvd_prod_of_subset S m.primeFactors (fun t : ℕ => t) hsub).trans
      (Nat.prod_primeFactors_dvd m)
  have hcnt : exp (S.card * Z) ≤ exp (15 * Z) := by
    rw [exp_nat_mul,←Finset.prod_const]
    apply le_trans (prod_le_prod₀ (fun _ _ => (exp_pos Z).le) (fun p h => (hp p h).2.2.le))
    rw [←Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hm hd)).trans hb
  have hcard := le_of_mul_le_mul_right (exp_le_exp.mp hcnt) (by linarith : 0 < Z)
  refine hpay.trans (mul_le_mul_of_nonneg_left (le_trans ?_
    (product_lower_arch hr (fun p h => he.trans (hp p h).2.2.le))) hs)
  exact sub_le_sub_left (div_le_div_of_nonneg_right hcard (by linarith)) _
set_option maxHeartbeats 5000000 in
theorem reflected_survival_arch {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 8.75 ≤ c.Z)
    {r s : ℝ} (hr₀ : 1 ≤ r) (he₀ : r+1 ≤ exp c.Z) (hs₀ : 0 ≤ s) (hpay : 1 ≤ s*(1-15/r))
    (hb : 2*(c.b-c.Y) ≤ 15*c.Z) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ)
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (s * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
  let U := deleted (P ++ seven) (N*prod a)
  let T := deleted (Q ++ seven) N
  have hsub : T ⊆ U := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hpr,h3,hz'⟩ := (hsmall p).mp (List.mem_toFinset.mp hp)
    have hle : c.z ≤ exp ξ :=
      exp_le_exp.mpr hlo
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr
      ((hbig p).mpr ⟨hpr,h3,hz'.trans hle⟩),dvd_mul_of_dvd_left hd _⟩
  have hs := c.sample_unit hcut hwidth ha
  have hmul : 1 ≤ s * ∏ p ∈ U \ T, (1-g p) := by
    obtain ⟨hq,hm⟩ := mem_product.mp ha
    obtain ⟨hr,hs'⟩ := mem_product.mp hm
    have hq' : a.1 ≤ c.Q := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)
    have hN : 0 < N := by omega
    have hn : (N:ℝ) ≤ exp c.b := (log_le_iff_le_exp (by positivity)).mp hl
    have hh : (a.1:ℝ) ≤ exp (c.b-2*c.Y) := (Nat.cast_le.mpr hq').trans
      (Nat.floor_le (exp_pos _).le)
    have hx : ((N*a.1:ℕ):ℝ) ≤ exp (15*c.Z) := by
      rw [Nat.cast_mul]
      apply (mul_le_mul hn hh (by positivity) (exp_pos _).le).trans
      rw [←exp_add,exp_le_exp]
      linarith
    apply omitted_product_arch hz hr₀ he₀ hs₀ hpay (Nat.mul_pos hN (mem_filter.mp hq).2.1.pos) hx
    intro p hp
    obtain ⟨hu',ht⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hu'
    obtain ⟨hpr,h3,hle'⟩ := (hbig p).mp (List.mem_toFinset.mp hp')
    have hlong (r : ℕ) (hr : r ∈ c.long) : ¬p ∣ r := by
      intro hdiv
      have he := (Nat.prime_dvd_prime_iff_eq hpr (mem_filter.mp hr).2.1).mp hdiv
      exact ((hle'.trans (exp_le_exp.mpr hhi)).trans_lt (c.long_gt hr)).ne
        (congrArg Nat.cast he)
    have hdiv : p ∣ N*a.1 := by
      have h' := hd
      rw [Cell.prod,←mul_assoc,←mul_assoc] at h'
      exact (hpr.dvd_mul.mp ((hpr.dvd_mul.mp h').resolve_right (hlong _ hs'))).resolve_right
        (hlong _ hr)
    refine ⟨hpr,hdiv,?_⟩
    by_contra! hle
    have hz' : (p:ℝ) ≤ c.z := hle
    have hpn : ¬ p ∣ N := fun hd' => ht (mem_filter.mpr
      ⟨List.mem_toFinset.mpr ((hsmall p).mpr ⟨hpr,h3,hz'⟩),hd'⟩)
    have hpu := (hpr.dvd_mul.mp hd).resolve_left hpn
    have hpd : p ∣ Cell.P c.z := dvd_prod_of_mem id
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hz')),hpr,h3⟩)
    exact hpr.ne_one ((hs.2.of_dvd_left hpu).eq_one_of_dvd (hpd.trans (dvd_mul_left _ _)))
  have hv : prob N (Q ++ seven) = V N c.z := by
    have h := reference_value (N:=N) (q:=1) hQ hsmall
    simpa [primeReference,prob] using h
  have hq := prob_range (N:=N) hQ (fun p hp => ((hsmall p).mp hp).2.1)
  have hp := prob_range (N:=N*prod a) hP (fun p hp => ((hbig p).mp hp).2.1)
  have ht := deleted_eq hQ N
  rw [hv] at ht
  have ht' : 0 ≤ ∏ p ∈ T, (1-g p) :=
    prod_nonneg (fun p h => sub_nonneg.mpr (g_pos ((hsmall p).mp
      (List.mem_toFinset.mp (mem_filter.mp h).1)).2.1).2.le)
  have hv' := deleted_eq hP (N*prod a)
  change prob (N*prod a) (P ++ seven) * (∏ p ∈ U, (1-g p)) = _ at hv'
  rw [← prod_sdiff hsub] at hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ hq.2.2,←ht,←hv']
  have hprod : 0 ≤ prob (N*prod a) (P ++ seven) * V N c.z * (∏ p ∈ T, (1-g p)) :=
    mul_nonneg (mul_nonneg (hp.2.2.le.trans hp.1) (hv ▸ (hq.2.2.le.trans hq.1))) ht'
  change prob (N*prod a) (P ++ seven) * (V N c.z * ∏ p ∈ T, (1-g p)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hmul hprod]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem reflected_survival300 {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 9.375 ≤ c.Z)
    (hb : 2*(c.b-c.Y) ≤ 15*c.Z) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ)
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (1.001275 * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
  have hx : 11780+1 ≤ exp c.Z := by
    have h := log_bound (a:=9375) (b:=1000) (x:=11781) (by decide) (by decide) (by decide +kernel)
    have hl := (log_le_iff_le_exp (by positivity : (0:ℝ)<(11781:ℕ))).mp h
    norm_num at hl
    exact le_trans (by norm_num : (11780:ℝ)+1 ≤ 11781)
      (hl.trans (exp_le_exp.mpr (by linarith only [hz])))
  exact reflected_survival_arch hl (by linarith only [hz]) (r:=11780) (s:=1.001275)
    (by norm_num) hx (by norm_num) (by norm_num) hb hlo hhi hcut hwidth hP hQ hbig hsmall a ha hu
end SpectralChen.Resolvent.Finite
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Resolvent SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos)
open SignedReflection.Reciprocal.Clock (P)
open Real Targets
variable {M ξ A : ℝ}
lemma vpos_arch {u : ℝ} (h : 8.75 ≤ u) : 0 < v (P u ++ seven) := by
  exact (prob_range (N:=1) (Clock.P_seven_nodup u) fun p hp =>
    ((Grid.mem_P_base (by linarith : 4.875 ≤ u)).mp hp).2.1).2.2
set_option maxHeartbeats 5000000 in
theorem scale_relative_arch (G : GRH) (c : Cell) (hz : 8.75 ≤ c.Z) (hx : 17 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) {a b e : ℝ}
    (hb : 0 ≤ b) (h : a ≤ b * (1-e))
    (h₁ : (1-e)*Ratio.value ξ ≤ Ratio.value c.Z) :
    a*V N c.z/v (P c.Z ++ seven) * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      b*M*c.Z/ξ*(1+A) := by
  have hξ : 0 < ξ := by linarith
  have hv := V_pos N c.z
  have hw := vpos_arch (by linarith : 8.75 ≤ c.Z)
  have hy := Ratio.value_pos G (by linarith : 13 ≤ ξ)
  have hv' : a*Ratio.value ξ ≤ b*Ratio.value c.Z := by
    linarith only [mul_le_mul_of_nonneg_left h₁ hb,mul_le_mul_of_nonneg_right h hy.le]
  have hr : a*(v (P ξ ++ seven) / v (P c.Z ++ seven)) ≤ b*c.Z/ξ := by
    rw [Ratio.value,Ratio.value] at hv'
    rw [←mul_div_assoc,div_le_div_iff₀ hw hξ]
    linarith only [hv']
  calc
    _ = (a*(v (P ξ ++ seven) / v (P c.Z ++ seven)))*M*(1+A) := by field_simp
    _ ≤ (b*c.Z/ξ)*M*(1+A) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hr hm) (by positivity)
    _ = _ := by ring
def scale300 (N : ℕ) (c : Cell) := 1.001275*V N c.z/v (P c.Z ++ seven)
lemma scale300_pos (_G : GRH) (c : Cell) (hz : 8.75 ≤ c.Z) (N : ℕ) :
    1 ≤ scale300 N c := by
  have hc : 8.75 ≤ c.Z := by linarith
  rw [scale300,le_div_iff₀ (vpos_arch hc),one_mul]
  have hh : v (P c.Z ++ seven) ≤ V N c.z := Grid.v_le_V_base (by linarith only [hc] : 4.875 ≤ c.Z) N
  exact hh.trans (le_mul_of_one_le_left (V_pos N c.z).le (by norm_num))
theorem scale300_ratio (G : GRH) (c : Cell) (hz : c.Z = 9.375) (hx : 17 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) :
    scale300 N c * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      1.002671*M*c.Z/ξ*(1+A) :=
  scale_relative_arch (a:=1.001275) (b:=1.002671) (e:=0.001392)
    G c (by linarith only [hz]) hx hm ha N (by norm_num) (by norm_num) (by
      rw [hz]
      linarith only [Gate.prod300,Ratio.Cut.upper_cut G hx])
end SignedReflection.Reciprocal.S09
namespace SpectralChen
namespace Intervals.Rows.Ordered
namespace Shift
open Real SmoothingLimit
set_option maxHeartbeats 5000000 in
private lemma span_mid340 {r : ℝ} (hr : 4.4 ≤ r) (ht : r ≤ 193) :
    0.05883*r ≤ 0.271 + r^2*(0.068*(20/(20^2+r^2))) +
      r^2*(0.110*(128/(128^2+r^2))) := by
  have h₀ : 0 < 20^2+r^2 := by positivity
  have h₁ : 0 < 128^2+r^2 := by positivity
  let P : ℝ := (27100-5883*r)*(20^2+r^2)*(128^2+r^2) +
    6800*20*r^2*(128^2+r^2)+11000*128*r^2*(20^2+r^2)
  have hp : 0 ≤ P := by
    rcases le_total r 15 with h15|h15
    · have hl : 0 ≤ r-4 := by linarith only [hr]
      have hu : 0 ≤ 15-r := by linarith only [h15]
      have hi : P*(15-4)^5 =
          69400371200*(r-4)^0*(15-r)^5 +
          160777055744*(r-4)^1*(15-r)^4 +
          216326672512*(r-4)^2*(15-r)^3 +
          279103394960*(r-4)^3*(15-r)^2 +
          226612954400*(r-4)^4*(15-r)^1 +
          71512084375*(r-4)^5*(15-r)^0 := by unfold P; ring
      apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < (15-4)^5)
      rw [hi]
      positivity
    rcases le_total r 27 with h27|h27
    · have hl : 0 ≤ r-15 := by linarith only [h15]
      have hu : 0 ≤ 27-r := by linarith only [h27]
      have hi : P*(27-15)^5 =
          71512084375*(r-15)^0*(27-r)^5 +
          500412204575*(r-15)^1*(27-r)^4 +
          1390984409590*(r-15)^2*(27-r)^3 +
          1854996199054*(r-15)^3*(27-r)^2 +
          1204556653763*(r-15)^4*(27-r)^1 +
          310180865443*(r-15)^5*(27-r)^0 := by unfold P; ring
      apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < (27-15)^5)
      rw [hi]
      positivity
    rcases le_total r 51 with h51|h51
    · have hl : 0 ≤ r-27 := by linarith only [h27]
      have hu : 0 ≤ 51-r := by linarith only [h51]
      have hi : P*(51-27)^5 =
          310180865443*(r-27)^0*(51-r)^5 +
          2243599674119*(r-27)^1*(51-r)^4 +
          6426902995774*(r-27)^2*(51-r)^3 +
          9308702952430*(r-27)^3*(51-r)^2 +
          7017946402319*(r-27)^4*(51-r)^1 +
          2155883519995*(r-27)^5*(51-r)^0 := by unfold P; ring
      apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < (51-27)^5)
      rw [hi]
      positivity
    rcases le_total r 98 with h98|h98
    · have hl : 0 ≤ r-51 := by linarith only [h51]
      have hu : 0 ≤ 98-r := by linarith only [h98]
      have hi : P*(98-51)^5 =
          2155883519995*(r-51)^0*(98-r)^5 +
          18145632028718*(r-51)^1*(98-r)^4 +
          61745598067208*(r-51)^2*(98-r)^3 +
          105059387949520*(r-51)^3*(98-r)^2 +
          87031232384048*(r-51)^4*(98-r)^1 +
          26378457316832*(r-51)^5*(98-r)^0 := by unfold P; ring
      apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < (98-51)^5)
      rw [hi]
      positivity
    · have hl : 0 ≤ r-98 := by linarith only [h98]
      have hu : 0 ≤ 193-r := by linarith only [ht]
      have hi : P*(193-98)^5 =
          26378457316832*(r-98)^0*(193-r)^5 +
          222568885499280*(r-98)^1*(193-r)^4 +
          711139796363600*(r-98)^2*(193-r)^3 +
          1020746057172440*(r-98)^3*(193-r)^2 +
          559627784435790*(r-98)^4*(193-r)^1 +
          8309562891377*(r-98)^5*(193-r)^0 := by unfold P; ring
      apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < (193-98)^5)
      rw [hi]
      positivity
  unfold P at hp
  field_simp
  linarith only [hp]
set_option maxHeartbeats 5000000 in
theorem tent340_bound {r w : ℝ} (hr : 0 ≤ r) (h₀ : w ≤ 0.554)
    (h₁ : r*w ≤ 0.05883) (h₂ : r^2*w ≤ 11.30) :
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
  · exact (show r^2*w ≤ 0.05883*r by nlinarith only [mul_le_mul_of_nonneg_right h₁ hr]).trans
      ((span_mid340 (by linarith only [h]) he).trans (add_le_add (add_le_add h₃ le_rfl) le_rfl))
  have hv : 1.34 ≤ r^2*(0.068*(20/(20^2+r^2))) := by
    field_simp
    nlinarith
  have hz : 9.74 ≤ r^2*(0.110*(128/(128^2+r^2))) := by
    field_simp
    nlinarith
  linarith only [h₂,h₃,hv,hz]
set_option maxHeartbeats 5000000 in
theorem tent340_domination {u A B v : ℝ} (hu : 34 ≤ u) (hA : A-u = 1/96)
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
  have hb : 2/u ≤ 0.05883 := (div_le_iff₀ hu0).mpr (by linarith)
  have hc : (2/(1/96)+2/(1/96))/u+5/u^2 ≤ 11.30 := by
    field_simp
    nlinarith
  simpa only [K,sq_abs] using tent340_bound (abs_nonneg _) (h₀.trans ha) (h₁.trans hb) (h₂.trans hc)
end Shift
section
open Finset Real SmoothingLimit SpectralChen.Intervals.Fourier
namespace Shift
set_option maxHeartbeats 5000000 in
theorem tent340_critical {u A B v : ℝ} (hu : 34 ≤ u) (hA : A-u = 1/96)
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
        (tent340_domination hu hA hAB hB hv τ (smoothlimit_gm_line grh hp hz)) (norm_nonneg _)
    simp [smoothlimit_gm_multiplicity,hz]
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm ((h₁.add h₂).add h₃)
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hm ((h₁.add h₂).add h₃)).trans ?_)
  rw [(h₁.add h₂).tsum_add h₃,h₁.tsum_add h₂,tsum_mul_left,tsum_mul_left,tsum_mul_left]
  exact tent35_mass_pair hq hp grh τ
set_option maxHeartbeats 5000000 in
theorem tent340_window {u A B v : ℝ} (hu : 34 ≤ u) (hA : A-u = 1/96)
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
    (tent340_critical hu hA hAB hB hv τ hq grh hp)).trans_eq (by ring)
end Shift
namespace Cell
variable (c : Cell)
set_option maxHeartbeats 5000000 in
theorem tent340_T5_strong (grh : smoothlimit_grh) (hh : c.h = 1/96) (hu : 34 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo) (d : ℕ) :
    c.T5 d 0.288 2.17 := by
  classical
  intro τ f hf χ hχ
  obtain ⟨hf',hf⟩ := mem_erase.mp hf
  have : NeZero f := ⟨(Nat.pos_of_mem_divisors hf).ne'⟩
  have hb := Shift.tent340_window hu (show c.Y-c.lo = 1/96 by unfold lo; linarith) h
    (show c.hi-c.U = 1/96 by unfold hi; linarith) hv τ hf' (χ := χ) grh
    (mem_filter.mp hχ).2
  have he := c.tent33_power (by linarith only [hu]) h hv χ τ
  rw [norm_sub_rev] at he
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he hb).trans (by linarith))
theorem tent340_T5 (grh : smoothlimit_grh) (hh : c.h = 1/96) (hu : 34 ≤ c.lo)
    (h : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo) (d : ℕ) :
    c.T5 d 0.288 2.17 :=
  c.tent340_T5_strong grh hh hu h hv d
end Cell
end
end Intervals.Rows.Ordered
namespace Resolvent.Finite
namespace Central3
open Lanes Real SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
variable {z : OpeningGroup} {P J : List ℕ} {N : ℕ} {t key ξ C M : ℝ} {c : Cell}
set_option maxHeartbeats 5000000 in
theorem Plan.narrow340 {H S G m : ℝ} (g : GRH) (grh : smoothlimit_grh)
    (hL : 42 ≤ log N) (hH : c.b ≤ H) (hw : log N ≤ c.b) (ht : t ≤ log N/2)
    (hD : 2 ≤ exp ξ) (hY : ξ ≤ c.Y-c.h)
    (hr : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hs : Fourier.mass (c.short N) ≤ S)
    (hh : c.h = 1/96) (hu : 34 ≤ c.lo) (hy : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo)
    (hwide : 28.75 ≤ c.b-2*c.Y) (hZ : 6.25 ≤ c.Z)
    (hg : G ≤ t-c.b+2*c.Y+3.21875) (hm : 0 < m) (hM : m ≤ M) :
    Plan c N P ξ t H S G m M := by
  refine ⟨hL,hH,hw,ht,hD,hY,hr,hs,c.tent340_T5 grh hh hu hy hv,?_,hm,hM,?_,
    spaced_spacing g hwide hZ N⟩
  · simp only [spacedCell]
    linarith only [hg]
  · unfold Cell.z
    linarith only [hZ,add_one_le_exp c.Z]
end Central3
section
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (B B_pos V V_pos tripleWeight)
open SpectralChen.Intervals.Rows.Quadratic (starred)
open Real SignedStep
variable {N q k : ℕ} {P : List ℕ} {z key t w : ℝ} {U : Bounds}
namespace MidInput
variable {c : Cell} {C M a ξ : ℝ} (h : MidInput c N P C M)
include h
set_option maxHeartbeats 5000000 in
theorem cut_triple98 {κ : ℝ} (hn : 4 ≤ N) (hL : 98 ≤ log N)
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
end
end Resolvent.Finite
end SpectralChen
namespace SignedReflection.Reciprocal.S09
namespace Gate
section
open SpectralChen.Intervals.Rows.Ordered Real Finset Targets
open SpectralChen.Resolvent.Finite
variable {k j : ℕ} {u v : ℝ}
def bin (k j : ℕ) := (∑ i ∈ Ioc k j, Grid.tick 32 i) + Grid.extra 32 j
def prefixCost (k j : ℕ) : Bool :=
  decide (100*(j-1)*bin k j + 100*k*2^52 ≤ 101*(j-1)*2^52)
structure Site (u : ℝ) : Prop where
  low : 8.75 ≤ u
  top : u ≤ 9.875
  data : ∃ k : ℕ, u = (k:ℝ)/32 ∧ (∀ j, k ≤ j → j ≤ 316 → prefixCost k j = true) ∧
    (bin k 316:ℝ)/2^52 ≤ log (9.875/u)
set_option maxHeartbeats 5000000 in
lemma at_bin (g : GRH) (hk : 280 ≤ k) (hj : k ≤ j)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp ((k:ℝ)/32) < (p:ℝ) ∧
      (p:ℝ) ≤ exp ((j:ℝ)/32)) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (bin k j:ℝ)/2^52 := by
  refine le_trans ?_ (Grid.grid_bound g (by decide : 32 ∣ 32) (by decide) (by omega) hj s ?_)
  · refine sum_le_sum fun p hp => one_div_le_one_div_of_le ?_ (by linarith)
    have h : (280:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [h,(hs p hp).2.1,add_one_le_exp ((k:ℝ)/32)]
  · intro p hp
    have h : (280:ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨(hs p hp).1,(exp_le_exp.mpr (by linarith only [h])).trans_lt
      (hs p hp).2.1,(hs p hp).2⟩
set_option maxHeartbeats 5000000 in
lemma prefix_log (hk : 280 ≤ k) (hj : k ≤ j) (hv : 0 < v)
    (h : ↑j - (1:ℝ) < v*32) (ht : prefixCost k j = true) :
    (bin k j:ℝ)/2^52 ≤ log (v/((k:ℝ)/32)) + 0.01 := by
  have hk' : (280:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0:ℝ) < (j:ℝ)-1 := by
    have hki : (k:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [hk',hki]
  have h₁ : (100:ℝ)*(↑(j-1:ℕ):ℝ)*bin k j + 100*k*2^52 ≤ 101*(↑(j-1:ℕ):ℝ)*2^52 :=
    by exact_mod_cast of_decide_eq_true ht
  rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at h₁
  have hp : 0 < (k:ℝ)/32 := by positivity
  have h₂ := log_le_sub_one_of_pos (div_pos hp hv)
  rw [log_div hp.ne' hv.ne'] at h₂
  rw [log_div hv.ne' hp.ne']
  have h₃ : (k:ℝ)/32/v ≤ k/((j:ℝ)-1) := by
    rw [div_le_div_iff₀ hv hpos]
    linarith only [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg k)]
  have h₄ : (bin k j:ℝ)/2^52 + k/((j:ℝ)-1) ≤ 1.01 := by
    apply le_of_mul_le_mul_right _ hpos
    rw [add_mul,div_mul_cancel₀ _ hpos.ne']
    linarith only [h₁]
  linarith only [h₂,h₃,h₄]
set_option maxHeartbeats 5000000 in
lemma near (g : GRH) (hu : Site u) (h : u ≤ v) (hv : v ≤ 9.875)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.01 := by
  obtain ⟨hl,_,k,rfl,hk,_⟩ := hu
  have h₁ : 280 ≤ k := by exact_mod_cast (show (280:ℝ) ≤ k by linarith)
  let j := ⌈v*32⌉₊
  have hv₀ : 0 < v := by linarith
  have h₂ : v * 32 ≤ (j:ℝ) := Nat.le_ceil _
  have h₃ : k ≤ j := by exact_mod_cast (show (k:ℝ) ≤ j by linarith only [h,h₂])
  have h₄ : j ≤ 316 := Nat.ceil_le.mpr (by push_cast; linarith only [hv])
  have h₅ : (j:ℝ) < v*32+1 := Nat.ceil_lt_add_one (by positivity)
  refine (at_bin g h₁ h₃ s ?_).trans (prefix_log h₁ h₃ hv₀ (by linarith only [h₅]) (hk j h₃ h₄))
  exact fun p hp => ⟨(hs p hp).1,(hs p hp).2.1,(hs p hp).2.2.trans
    (exp_le_exp.mpr (by linarith only [h₂]))⟩
set_option maxHeartbeats 5000000 in
lemma attach (g : GRH) (hu : Site u) (hv : 9.875 ≤ v) {e : ℝ}
    (ht : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ exp 9.875 ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) →
      (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/9.875) + e)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + e := by
  obtain ⟨hl,hu,k,rfl,_,hf⟩ := hu
  have h₁ : 280 ≤ k := by exact_mod_cast (show (280:ℝ) ≤ k by linarith)
  have h₂ : k ≤ 316 := by exact_mod_cast (show (k:ℝ) ≤ 316 by linarith)
  rw [← sum_filter_add_sum_filter_not s fun p : ℕ => (p:ℝ) ≤ exp 9.875]
  apply (add_le_add ((at_bin g h₁ h₂ _ ?_).trans hf) (ht _ ?_)).trans
  · have hp : 0 < (k:ℝ)/32 := by linarith
    have hv' : 0 < v := by linarith
    rw [log_div (by norm_num) hp.ne',log_div hv'.ne' (by norm_num),log_div hv'.ne' hp.ne']
    linarith
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact ⟨(hs p hm).1,(hs p hm).2.1,he.trans_eq (by norm_num)⟩
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact ⟨(hs p hm).1,(not_le.mp he).le,(hs p hm).2.2⟩
theorem mid (g : GRH) (hu : Site u) (hv : 9.875 ≤ v) :
    ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) →
      (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.002 :=
  attach g hu hv (t2_grid g le_rfl hv)
theorem far (g : GRH) (hu : Site u) (hv : 17 ≤ v) :
    ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) →
      (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.001265 :=
  attach g hu (by linarith : 9.875 ≤ v) (t2_grid_far g le_rfl (by linarith) hv)
end
section
open Real Finset Targets SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite
variable {u : ℝ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem initial (g : GRH) (h : Site u) : Middle.Initial u 0.011 := by
  intro v hv s hs
  have he : 2000 ≤ exp u := by
    have hx := log_bound (a:=35) (b:=4) (x:=2000) (by decide) (by decide) (by decide +kernel)
    norm_num at hx
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<2000)).mp (by linarith only [h.low,hx])
  have he' : exp u ≤ exp v := exp_le_exp.mpr hv
  have hr := SignedReflection.Reciprocal.reciprocal_tail
    (by norm_num : (0:ℝ) < 1000) (show 1000 ≤ exp v by linarith)
    s (fun p hp => ⟨by linarith only [he,(hs p hp).2.1],(hs p hp).2.2⟩)
  rw [sum_sub_distrib] at hr
  have hb : (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.01 := by
    rcases le_total v 9.875 with hh|hh
    · exact near g h hv hh s hs
    · linarith only [mid g h hh s hs]
  linarith only [hr,hb,show 0 ≤ 1/exp v by positivity]
end
section
open Real
section
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
private theorem prefix300 (i : ℕ) (hl : 300 ≤ i) (hh : i ≤ 316) :
    prefixCost 300 i = true := by
  interval_cases i <;> decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem site300 : Site 9.375 := by
  refine ⟨by norm_num,by norm_num,300,by norm_num,prefix300,?_⟩
  have hh : (bin 300 316 : ℝ)*1000000 ≤ 51929*2^52 := by
    exact_mod_cast (show bin 300 316 * 1000000 ≤ 51929*2^52 by decide +kernel)
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<2^3/(9.875/9.375)^40)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,hh,log_two_gt_d9]
end
section
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
private theorem prefix280 (i : ℕ) (hl : 280 ≤ i) (hh : i ≤ 316) :
    prefixCost 280 i = true := by
  interval_cases i <;> decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem site280 : Site 8.75 := by
  refine ⟨by norm_num,by norm_num,280,by norm_num,prefix280,?_⟩
  have hh : (bin 280 316 : ℝ)*1000000 ≤ 119970*2^52 := by
    exact_mod_cast (show bin 280 316 * 1000000 ≤ 119970*2^52 by decide +kernel)
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<2^11/(9.875/8.75)^63)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,hh,log_two_gt_d9]
end
end
end Gate
namespace FoldGate
section
open SpectralChen.Intervals.Rows.Ordered Real Finset Targets
open SpectralChen.Resolvent.Finite
variable {k j : ℕ} {u v : ℝ}
def bin (k j : ℕ) := (∑ i ∈ Ioc k j, Grid.tick 32 i) + Grid.extra 32 j
def prefixCost (k j : ℕ) : Bool :=
  decide (100*(j-1)*bin k j + 100*k*2^52 ≤ 101*(j-1)*2^52)
structure Site (u : ℝ) : Prop where
  low : 7.5 ≤ u
  top : u ≤ 8.75
  data : ∃ k : ℕ, u = (k:ℝ)/32 ∧ (∀ j, k ≤ j → j ≤ 280 → prefixCost k j = true) ∧
    (bin k 280:ℝ)/2^52 ≤ log (8.75/u)
set_option maxHeartbeats 5000000 in
lemma at_bin (g : GRH) (hk : 240 ≤ k) (hj : k ≤ j)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp ((k:ℝ)/32) < (p:ℝ) ∧
      (p:ℝ) ≤ exp ((j:ℝ)/32)) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ (bin k j:ℝ)/2^52 := by
  refine le_trans ?_ (Grid.grid_bound g (by decide : 32 ∣ 32) (by decide) (by omega) hj s ?_)
  · refine sum_le_sum fun p hp => one_div_le_one_div_of_le ?_ (by linarith)
    have h : (240:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [h,(hs p hp).2.1,add_one_le_exp ((k:ℝ)/32)]
  · intro p hp
    have h : (240:ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨(hs p hp).1,(exp_le_exp.mpr (by linarith only [h])).trans_lt
      (hs p hp).2.1,(hs p hp).2⟩
set_option maxHeartbeats 5000000 in
lemma prefix_log (hk : 240 ≤ k) (hj : k ≤ j) (hv : 0 < v)
    (h : ↑j - (1:ℝ) < v*32) (ht : prefixCost k j = true) :
    (bin k j:ℝ)/2^52 ≤ log (v/((k:ℝ)/32)) + 0.01 := by
  have hk' : (240:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0:ℝ) < (j:ℝ)-1 := by
    have hki : (k:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [hk',hki]
  have h₁ : (100:ℝ)*(↑(j-1:ℕ):ℝ)*bin k j + 100*k*2^52 ≤ 101*(↑(j-1:ℕ):ℝ)*2^52 :=
    by exact_mod_cast of_decide_eq_true ht
  rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one] at h₁
  have hp : 0 < (k:ℝ)/32 := by positivity
  have h₂ := log_le_sub_one_of_pos (div_pos hp hv)
  rw [log_div hp.ne' hv.ne'] at h₂
  rw [log_div hv.ne' hp.ne']
  have h₃ : (k:ℝ)/32/v ≤ k/((j:ℝ)-1) := by
    rw [div_le_div_iff₀ hv hpos]
    linarith only [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg k)]
  have h₄ : (bin k j:ℝ)/2^52 + k/((j:ℝ)-1) ≤ 1.01 := by
    apply le_of_mul_le_mul_right _ hpos
    rw [add_mul,div_mul_cancel₀ _ hpos.ne']
    linarith only [h₁]
  linarith only [h₂,h₃,h₄]
set_option maxHeartbeats 5000000 in
lemma low_near (g : GRH) (hu : Site u) (h : u ≤ v) (hv : v ≤ 8.75)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.01 := by
  obtain ⟨hl,_,k,rfl,hk,_⟩ := hu
  have h₁ : 240 ≤ k := by exact_mod_cast (show (240:ℝ) ≤ k by linarith)
  let j := ⌈v*32⌉₊
  have hv₀ : 0 < v := by linarith
  have h₂ : v * 32 ≤ (j:ℝ) := Nat.le_ceil _
  have h₃ : k ≤ j := by exact_mod_cast (show (k:ℝ) ≤ j by linarith only [h,h₂])
  have h₄ : j ≤ 280 := Nat.ceil_le.mpr (by push_cast; linarith only [hv])
  have h₅ : (j:ℝ) < v*32+1 := Nat.ceil_lt_add_one (by positivity)
  refine (at_bin g h₁ h₃ s ?_).trans (prefix_log h₁ h₃ hv₀ (by linarith only [h₅]) (hk j h₃ h₄))
  exact fun p hp => ⟨(hs p hp).1,(hs p hp).2.1,(hs p hp).2.2.trans
    (exp_le_exp.mpr (by linarith only [h₂]))⟩
set_option maxHeartbeats 5000000 in
lemma attach (g : GRH) (hu : Site u) (hv : 8.75 ≤ v) {e : ℝ}
    (ht : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ exp 8.75 < (p:ℝ) ∧ (p:ℝ) ≤ exp v) →
      (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/8.75) + e)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + e := by
  obtain ⟨hl,hu,k,rfl,_,hf⟩ := hu
  have h₁ : 240 ≤ k := by exact_mod_cast (show (240:ℝ) ≤ k by linarith)
  have h₂ : k ≤ 280 := by exact_mod_cast (show (k:ℝ) ≤ 280 by linarith)
  rw [← sum_filter_add_sum_filter_not s fun p : ℕ => (p:ℝ) ≤ exp 8.75]
  apply (add_le_add ((at_bin g h₁ h₂ _ ?_).trans hf) (ht _ ?_)).trans
  · have hp : 0 < (k:ℝ)/32 := by linarith
    have hv' : 0 < v := by linarith
    rw [log_div (by norm_num) hp.ne',log_div hv'.ne' (by norm_num),log_div hv'.ne' hp.ne']
    linarith
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact ⟨(hs p hm).1,(hs p hm).2.1,he.trans_eq (by norm_num)⟩
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact ⟨(hs p hm).1,(not_le.mp he),(hs p hm).2.2⟩
lemma near (g : GRH) (hu : Site u) (h : u ≤ v) (hv : v ≤ 9.875)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.01 := by
  rcases le_total v 8.75 with e|e
  · exact low_near g hu h e s hs
  exact attach g hu e (Gate.near g Gate.site280 e hv) s hs
theorem mid (g : GRH) (hu : Site u) (hv : 9.875 ≤ v) :
    ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp v) →
      (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.002 :=
  attach g hu (by linarith : 8.75 ≤ v) (Gate.mid g Gate.site280 hv)
end
section
open Real Finset Targets SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite
variable {u : ℝ}
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem initial (g : GRH) (h : Site u) : Middle.Initial u 0.011 := by
  intro v hv s hs
  have he : 1500 ≤ exp u := by
    have hx := log_bound (a:=30) (b:=4) (x:=1500) (by decide) (by decide) (by decide +kernel)
    norm_num at hx
    exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<1500)).mp (by linarith only [h.low,hx])
  have he' : exp u ≤ exp v := exp_le_exp.mpr hv
  have hr := SignedReflection.Reciprocal.reciprocal_tail
    (by norm_num : (0:ℝ) < 1000) (show 1000 ≤ exp v by linarith)
    s (fun p hp => ⟨by linarith only [he,(hs p hp).2.1],(hs p hp).2.2⟩)
  rw [sum_sub_distrib] at hr
  have hb : (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.01 := by
    rcases le_total v 9.875 with hh|hh
    · exact near g h hv hh s hs
    · linarith only [mid g h hh s hs]
  linarith only [hr,hb,show 0 ≤ 1/exp v by positivity]
end
end FoldGate
section
open Real Finset Targets SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite
variable {u v : ℝ}
def SiteX (u : ℝ) : Prop := FoldGate.Site u ∨ Gate.Site u ∨ 9.875 ≤ u
namespace SiteX
lemma low (h : SiteX u) : 7.5 ≤ u := by
  rcases h with h|h|h
  · exact h.low
  · linarith only [h.low]
  · linarith only [h]
lemma initial (g : GRH) (h : SiteX u) : Middle.Initial u 0.011 := by
  rcases h with h|h|h
  · exact FoldGate.initial g h
  · exact Gate.initial g h
  · intro v hv s hs
    linarith only [Middle.initial_high g h v hv s hs]
end SiteX
end
end SignedReflection.Reciprocal.S09
namespace ChenTent.RiseGrid
open ChenTent.Split12
open ChenTent.Medium (num edge start finish)
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s H P : ℕ} {L : ℝ}
variable {S : Finset ℕ} {w : ℕ → ℝ}
def room (L : ℝ) (S : Finset ℕ) (j i : ℕ) :=
  log (edge L i / edge L j) + 0.01 - ChenTent.Split12.mass L S i
def extraFar (i : ℕ) : ℝ := if 233 ≤ i then 0.000735 else 0
def extraMid (i : ℕ) : ℝ := if 24 ≤ i then 0.008 else 0
variable {x u : ℝ}
def part (x : ℝ) (k : ℕ) := min x ((↑(k-3:ℕ):ℝ)*0.0033)
lemma part_le (x : ℝ) (i : ℕ) : part x i ≤ x := min_le_left _ _
lemma part_mono (x : ℝ) (i : ℕ) : part x i ≤ part x (i+1) :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by norm_num))
lemma part_full (hx : x ≤ 0.0198) (hk : 9 ≤ i) : part x i = x := by
  have h : (6:ℝ) ≤ ↑(i-3:ℕ) := by exact_mod_cast (show 6 ≤ i-3 by omega)
  exact min_eq_left (by linarith)
set_option maxHeartbeats 5000000 in
lemma part_step (hf : fits H P = true) (hx : x ≤ 0.0198) (k : ℕ) (hk : 3 ≤ k) :
    rate H 8 * (part x (k+1)-part x k) ≤ rate H k * (part x (k+1)-part x k) := by
  rcases le_or_gt k 8 with h|h
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (part_mono x k))
    have h₁ : rate H 4 ≤ rate H 3 := rates hf (by decide : 3 < 733)
    have h₂ : rate H 5 ≤ rate H 4 := rates hf (by decide : 4 < 733)
    have h₃ : rate H 6 ≤ rate H 5 := rates hf (by decide : 5 < 733)
    have h₄ : rate H 7 ≤ rate H 6 := rates hf (by decide : 6 < 733)
    have h₅ : rate H 8 ≤ rate H 7 := rates hf (by decide : 7 < 733)
    interval_cases k <;> linarith only [h₁,h₂,h₃,h₄,h₅]
  · rw [part_full hx (by omega : 9 ≤ k+1),part_full hx h,sub_self,mul_zero,mul_zero]
private lemma lower_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : x*b ≤ b-a) :
    x ≤ log (b/a) := by
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  rw [log_div hb.ne' ha.ne']
  have h' : a/b ≤ 1-x := (div_le_iff₀ hb).mpr (by linarith only [he])
  linarith only [h,h']
set_option maxHeartbeats 5000000 in
lemma exact_room (g : GRH) (hL : 102 ≤ L) (hu : SignedReflection.Reciprocal.S09.Gate.Site u)
    (hx : x ≤ 0.0198) (he : x*u ≤ u-edge L 3)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p)
    (i : ℕ) (hi : 4 ≤ i) : 0 ≤ room L S 3 i - part x i - extraFar i - extraMid i := by
  have h₀ : 0 < L := by linarith
  have hu' : 0 < u := by linarith [hu.low]
  have hj : 0 < edge L 3 := by unfold edge num; positivity
  have hv : 0 < edge L i := by unfold edge num; positivity
  have hm : Monotone (edge L) := monotone_nat_of_le_succ (fun k => inc k (by linarith))
  by_cases ha : u ≤ edge L i
  · have hp (p : ℕ) (h : p ∈ under L S i) :
        Nat.Prime p ∧ exp u < (p:ℝ) ∧ (p:ℝ) ≤ exp (edge L i) := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      obtain ⟨hpr,hp'⟩ := hs p h₁
      have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      exact ⟨hpr,(lt_log_iff_exp_lt h₁).mp hp',(log_le_iff_le_exp h₁).mp h₂⟩
    have hb : ChenTent.Split12.mass L S i ≤ log (edge L i/u) + 0.01 - extraFar i - extraMid i := by
      unfold extraFar extraMid ChenTent.Split12.mass
      split_ifs with hf hm'
      · have h17 : 17 ≤ edge L i := by
          apply le_trans _ (hm hf)
          norm_num [edge,num]
          linarith
        have hh := SignedReflection.Reciprocal.S09.Gate.far g hu h17 (under L S i) hp
        linarith only [hh]
      · omega
      · have h9 : 9.875 ≤ edge L i := by
          apply le_trans _ (hm (show 24 ≤ i by omega))
          norm_num [edge,num]
          linarith
        have hh := SignedReflection.Reciprocal.S09.Gate.mid g hu h9 (under L S i) hp
        linarith only [hh]
      · rw [sub_zero,sub_zero]
        rcases le_total (edge L i) 9.875 with h|h
        · exact SignedReflection.Reciprocal.S09.Gate.near g hu ha h (under L S i) hp
        · have hh := SignedReflection.Reciprocal.S09.Gate.mid g hu h (under L S i) hp
          linarith only [hh]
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
    have hb : part x i ≤ log (edge L i / edge L 3) := by
      apply lower_log hj hv
      rcases le_or_gt 9 i with h|h
      · have hh : edge L 9 ≤ edge L i := hm h
        rw [part_full hx h]
        have hg := mul_le_mul_of_nonneg_right hx hv.le
        norm_num [edge,num] at hh
        unfold edge num at hg ⊢
        push_cast at hg ⊢
        linarith only [hg,hh,h₀]
      · have hp := mul_le_mul_of_nonneg_right
          (min_le_right x ((↑(i-3:ℕ):ℝ)*0.0033)) hv.le
        interval_cases i <;> norm_num [edge,num,part] at hp ⊢ <;> linarith only [hp,h₀]
    have hf : extraFar i ≤ 0.000735 := by unfold extraFar; split <;> norm_num
    have hm' : extraMid i ≤ 0.008 := by unfold extraMid; split <;> norm_num
    unfold room ChenTent.Split12.mass
    rw [hem,sum_empty]
    linarith only [hb,hf,hm']
set_option maxHeartbeats 5000000 in
lemma exact_step (hx₀ : 0 ≤ x) (hw : Local L S w H) (hf : fits H P = true) (g : GRH)
    (hL : 102 ≤ L) (hu : SignedReflection.Reciprocal.S09.Gate.Site u) (hx : x ≤ 0.0198) (he : x*u ≤ u-edge L 3)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p) (he' : edge L 3 ≤ u)
    (k : ℕ) (ha : 3 ≤ k) (hk : k ≤ 733) :
    target w L S k + rate H k * (room L S 3 k - part x k - extraFar k - extraMid k)
      + rate H 8*part x k + rate H 232*extraFar k + rate H 23*extraMid k + ∑ i ∈ range 3, charge H i ≤
      rate H 0 * 0.01 + ∑ i ∈ range k, charge H i := by
  induction k, ha using Nat.le_induction with
  | base =>
    have hem : under L S 3 = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp hh
      exact (he'.trans_lt (hs p hp).2).not_ge hh
    have h₀ : 0 < L := by linarith
    have hh : edge L 3 ≠ 0 := by unfold edge num; positivity
    have hf₀ : extraFar 3 = 0 := by norm_num [extraFar]
    have hm₀ : extraMid 3 = 0 := by norm_num [extraMid]
    have hx₁ : part x 3 = 0 := by simp [part,hx₀]
    simp only [hx₁,target,room,ChenTent.Split12.mass,hem,sum_empty,div_self hh,log_one,zero_add,sub_zero,hf₀,hm₀]
    linarith only [rates_le hf hk]
  | succ k ha ih =>
    have hi : k < 733 := hk
    have h₀ := mul_le_mul_of_nonneg_right (rates hf hi)
      (exact_room g hL hu hx he hs (k+1) (by omega))
    have add : rate H 232 * (extraFar (k+1)-extraFar k) =
        rate H k * (extraFar (k+1)-extraFar k) := by
      by_cases h : k = 232
      · rw [h]
      have heq : extraFar (k+1) = extraFar k := by
        unfold extraFar; split_ifs <;> first | rfl | omega
      rw [heq,sub_self,mul_zero,mul_zero]
    have addM : rate H 23 * (extraMid (k+1)-extraMid k) =
        rate H k * (extraMid (k+1)-extraMid k) := by
      by_cases h : k = 23
      · rw [h]
      have heq : extraMid (k+1) = extraMid k := by
        unfold extraMid; split_ifs <;> first | rfl | omega
      rw [heq,sub_self,mul_zero,mul_zero]
    conv_rhs => rw [sum_range_succ]
    have h₁ := ih hi.le
    have h99 : 99 ≤ L := by linarith
    unfold room at h₁ h₀ ⊢
    linarith only [h₁,h₀,add,addM,part_step hf hx k ha,box_sum hw h99 hi,delta (j:=3) H h99 k]
set_option maxHeartbeats 5000000 in
theorem exact_grid (hx₀ : 0 ≤ x) (hw : Local L S w (t H)) (g : GRH) (hL : 102 ≤ L)
    (hu : SignedReflection.Reciprocal.S09.Gate.Site u) (hx : x ≤ 0.0198) (he : x*u ≤ u-edge L 3)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p ∧ log p ≤ L/3) (he' : edge L 3 ≤ u) :
    ∑ q ∈ S, w q + rate (t H) 8*x + rate (t H) 232*0.000735 ≤
      ((fullPrice H:ℝ)-rebate H 3)/1000000 + (rate (t H) 0 - rate (t H) 23)*0.008 := by
  have hf := fit_at H
  have hh := t_pos H
  have hr : ∀ p ∈ S, Nat.Prime p ∧ u < log p := fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩
  have htt : under L S 733 = S := by
    rw [under,finish]
    exact filter_true_of_mem fun p hp => (hs p hp).2.2
  have hm := exact_step hx₀ hw hf g hL hu hx he hr he' 733 (by decide) le_rfl
  have hpp := price hf hh
  have h := mul_nonneg (rate_pos (t H) 733) (exact_room g hL hu hx he hr 733 (by decide))
  have hreb : rebate H 3 * (t H*D^2) ≤ ((List.range 3).map (cost (t H))).sum :=
    Nat.div_mul_le_self _ _
  have hb : (rebate H 3:ℝ)/1000000 ≤ ∑ i ∈ range 3, charge (t H) i := by
    rw [show ∑ i ∈ range 3, charge (t H) i =
        (((List.range 3).map (cost (t H))).sum:ℝ) / ((t H:ℝ)*1000000*D^2) from
      Medium.eq_cost_any (cost (t H)) _ _]
    apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hreb) (by positivity))
    push_cast
    have hD := D_pos
    exact le_of_eq (by field_simp)
  rw [target,htt] at hm
  have ht : extraFar 733 = 0.000735 := by norm_num [extraFar]
  have ht' : extraMid 733 = 0.008 := by norm_num [extraMid]
  rw [ht,ht',part_full hx (by decide : 9 ≤ 733)] at hm h
  linarith only [hm,h,hb,hpp]
end ChenTent.RiseGrid
namespace SignedReflection.Reciprocal.S09.TwelveCell
namespace CutKernelTwelveCellExtend111
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨111,112,32,1793,1181834614214563,5859183115209017,5512,256,5136868199044128,134544107662⟩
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
def block0:=openRows 7 14208 0x130a2001b022001ac220013022000b022001ac2200130220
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
end CutKernelTwelveCellExtend111
namespace CutKernelTwelveCellExtend110
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨110,111,32,1777,1180888858292815,5859183115209017,5470,256,5136868199044128,146046247214⟩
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
def p175:CPX p:=by
 have h:=prep p160 15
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
def block0:=openRows 9 14080 0xac22001b0220013022000ac22001302200130220012ca20013022000b0220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 328 544 true block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 328 544 true table = true :=
  b0.entire p175.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end CutKernelTwelveCellExtend110
namespace CutKernelTwelveCellExtend109
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨109,110,32,1761,1180888858292815,5859183115209017,5428,256,5136868199044128,158531701580⟩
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
def p173:CPX p:=by
 have h:=prep p160 13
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
def block0:=openRows 11 13952 0xb0220012ca20013022000b0220012c22000b0220013022000ac220012c22000b022000b0220
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 326 544 true block0 :=
  restart p160.ok q384.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 326 544 true table = true :=
  b0.entire p173.ok q391.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end CutKernelTwelveCellExtend109
end SignedReflection.Reciprocal.S09.TwelveCell
end
