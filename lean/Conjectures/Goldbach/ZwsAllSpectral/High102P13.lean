import Conjectures.Goldbach.ZwsAllSpectral.High102P12

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SignedReflection.Reciprocal.S09.Triad
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open ChenTent.Late.Edge (feeAt feeAt_pos priceCode)
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def ratioFee (b : Bool) : ℝ := if b then 1.00104 else 1.0013
def scaler (b : Bool) (N : ℕ) (c : Cell) := if b then scale105 N c else scaleLow N c
def normal (z : OpeningGroup) : OpeningGroup := { z with G := z.G-824, b := 6*z.b }
lemma fee_pos (H : ℕ) : 0 < feeAt H := lt_of_lt_of_le (by norm_num) (feeAt_pos H)
variable {b : Bool}
structure Scene (b : Bool) (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 111 ≤ log N
  limited : log N ≤ 136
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
  high : b = true → 116 ≤ log N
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
    · exact S09.scale105_pos G c (by linarith only [d.start,d.high rfl]) N
  · rw [mul_comm]
    exact ChenTent.Late.Edge.edge_price G hL (by linarith only [d.limited]) hh c d.top d.start d.floor
  · cases b
    · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
    · exact reflected_survival105 d.top.ge (by linarith only [d.start,d.high rfl]) (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
end Scene
end
section
variable {b : Bool}
section
def ratioCode (b : Bool) : ℕ := if b then 100104 else 100130
lemma m_repr (H : ℕ) : (priceCode H:ℝ) = feeAt H * 100000 := by
  unfold feeAt; ring
lemma ratio_repr (b : Bool) : (ratioCode b:ℝ) = ratioFee b * 100000 := by
  cases b <;> norm_num [ratioFee,ratioCode]
def discount (b : Bool) : ℝ := if b then 0.997885 else 0.99768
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
  · have hz₁ : 10.5 ≤ c.Z := by linarith only [d.start,d.high rfl]
    apply (mul_le_mul_of_nonneg_left (S09.scale105_ratio G c hz₁ hξ hm ha N)
      (discount_nonneg true)).trans
    norm_num [discount,ratioFee]
    simp only [div_eq_mul_inv] at hp ⊢
    linarith only [hp]
def Adequate (_b : Bool) (_N : ℕ) (z : OpeningGroup) : Prop :=
  val z.m ≤ feeAt z.H
theorem adequate_low (hn : 100000*z.m ≤ priceCode z.H*S) :
    Adequate b N z := by
  have he : (100000:ℝ)*z.m ≤ priceCode z.H*S := by exact_mod_cast hn
  rw [m_repr] at he
  unfold Adequate
  rw [val,div_le_iff₀ SpectralChen.Lanes.positive]
  linarith only [he]
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
lemma foundation (G : GRH) (e : Central3.Entry r (normal z)) (hl : r.left ≤ log N)
    (hu : log N ≤ (r.hi:ℝ)/128) (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.301 ≤ val z.W)
    (hg : (z.G:ℝ)/z.d ≤ (↑(normal z).G:ℝ)/z.d + 3.21875)
    (hm : 0 < val z.m) (hM : Adequate b N z) :
    Central3.Plan c N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) (val z.m) (feeAt z.H) := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  refine Central3.Plan.of_grh G G.complete (by linarith only [hL]) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width ?_ ?_ ?_ ?_ ?_ ?_ hm hM
  · unfold Cell.lo; linarith [d.floor]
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
def tr (z : OpeningGroup) (k t : ℕ) := fetch (Central3.terminal z true (depth z) t).u k
def certificate3 (z : OpeningGroup) := checkTables z.K z.n && Central3.verified z true
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 65536 in
theorem adjusted {R : ℕ} (G : GRH) (e : Central3.Entry r (normal z))
    (hv : z.valid = true) (hi : (certificate3 z) = true) (hd : z.K ∣ 32) (hz : z.d = 256)
    (ha : Central3.accept z true (depth z) R = true)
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
  have p := d.foundation G e hl hu hy hS hg e.hm hpay
  obtain ⟨htab,hcert⟩ := Bool.and_eq_true _ _ |>.mp hi
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (scaler b N c)) ((feeAt z.H)/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (Central3.initial z true)) :=
    Central3.reflected_plan hv htab hcert h p (SpectralChen.Lanes.split hx)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [hN,hl]
  have htrans := Central3.transfer (ref := true) G hv htab hcert hd
    (by linarith only [hx] : 4.875 ≤ (t:ℝ)/z.K) (r:=t) rfl ht
    ha hle hp (div_pos (fee_pos z.H) (by norm_num) : (0:ℝ) < (feeAt z.H)/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.cut_weighted_triple_bound hn d.large (discount_nonneg b) (gain d) d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [Central3.result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (fee_weight d G (fee_pos z.H).le (val_nonneg _))
end
end
section
def limitCost (strong : Bool) : ℕ := if strong then 9932400 else 9999560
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
    (h : (1-(limitCost b:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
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
    have h₁ : (1-(limitCost true:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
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
  decide (z.K ∣ 32 ∧ 1301*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) &&
  (normal z).valid && z.valid && (certificate3 z) && TFlex.verified z (height z) &&
  TFlex.accept z (height z) (depth z) L && Central3.accept z true (depth z) R
def shape (b : Bool) (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 111*128 ≤ r.lo ∧ r.hi ≤ 136*128 ∧ 91*r.hi ≤ 1000*r.iz ∧ 1000*r.iz ≤ 92*r.lo ∧
      r.hi+6 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 63*r.hi*z.K ≤ 500*128*t ∧ 5*128*t ≤ r.lo*z.K ∧
      17*z.K ≤ t ∧ (b = false → r.hi ≤ 124*128) ∧ (b = true → 116*128 ≤ r.lo))
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (TFlex.minus r z (height z)) (TFlex.debit r z (height z)) (tr z (r.k z) t) r.iz z.K t z.H b
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  Central3.chkAux it.1 (normal z) && Triad.shape b z it.1 it.2 L R &&
  pays (Grid.extra z.K (it.1.lower z)) && pays (Grid.extra z.K it.2) &&
  antiCheck z.n (TFlex.one it.1 z (height z)) && receipt z it.1 it.2 b
def validBook (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  accepts z L R && reaches (128*z.H) (128*z.lo) xs && xs.all (rowCheck z L R b)
end
section
variable {L R i j : ℕ} {x y : Pair} {b : Bool} {xs ys : List Item}
def prJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt false,depth z,z.K,TFlex.initial z (height z)⟩
def refJob (z : OpeningGroup) : Job :=
  ⟨z.n,OpeningGroup.capInt true,depth z,z.K,Central3.initial z true⟩
def localRead (z : OpeningGroup) (L R : ℕ) (b : Bool) (r : Row) (t : ℕ) (a d : Pair) :=
  Central3.chkAux r (normal z) && Triad.shape b z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t z.H b
def resumeCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (i : ℕ) (x : Pair)
    (j : ℕ) (y : Pair) (xs : List Item) :=
  xs.all fun p =>
    let r := p.1
    let t := p.2
    decide (i ≤ (prJob z).len (r.lower z) ∧ j ≤ (refJob z).len t) &&
      localRead z L R b r t ((prJob z).resume i x (r.lower z))
        ((refJob z).resume j y t)
def RowsOK (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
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
theorem RowsOK.join (f : RowsOK z L R b xs) (g : RowsOK z L R b ys) :
    RowsOK z L R b (xs ++ ys) := by
  rw [RowsOK, List.all_append, Bool.and_eq_true]
  exact ⟨f,g⟩
theorem RowsOK.entire (f : RowsOK z L R b xs)
    (hp : (prJob z).Point ((prJob z).len L) x)
    (hq : (refJob z).Point ((refJob z).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 1301*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) = true)
    (hn : (normal z).valid = true) (hv : z.valid = true) (hc : (certificate3 z) = true) (hc' : TFlex.verified z (height z) = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hs,hn⟩,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
end
end SignedReflection.Reciprocal.S09.Triad
namespace ChenTent.Late.Edge99
open Real Finset MeasureTheory SignedReflection.Targets SignedReflection.Reciprocal
open scoped ArithmeticFunction
variable {a R b y w x u : ℝ} {p : ℕ}
set_option maxHeartbeats 5000000 in
lemma psi_gap (hu : 31 ≤ u) :
    Chebyshev.psi (exp u) - Chebyshev.theta (exp u) ≤ 9 * exp (u/2) := by
  have h (j : ℕ) (hj : 3 ≤ j) :
      Chebyshev.psi (exp u ^ (1 / (j:ℝ))) ≤ (Real.log 4 + 4) * (exp (u/2)/4) := by
    apply (Chebyshev.psi_le_const_mul_self (by positivity)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Real.rpow_le_rpow_of_exponent_le (one_le_exp_iff.mpr (by linarith : 0 ≤ u))
      (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) (by exact_mod_cast hj))).trans
    rw [←Real.exp_mul,le_div_iff₀ (by norm_num)]
    have hh : 4 ≤ exp (u/2-u*(1/3)) := by linarith only [hu,add_one_le_exp (u/2-u*(1/3))]
    apply (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq
    rw [←exp_add]
    congr 1
    ring
  have hh : Chebyshev.psi (exp u ^ (1 / (↑(2:ℕ):ℝ))) ≤ (Real.log 4 + 4) * exp (u/2) := by
    apply (Chebyshev.psi_le_const_mul_self (by positivity)).trans_eq
    rw [←Real.exp_mul]
    push_cast
    ring_nf
  have h4 : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  linarith only [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (exp u),
    hh,h 3 (by decide),h 5 (by decide),
    mul_le_mul_of_nonneg_right h4 (exp_pos (u/2)).le,exp_pos (u/2)]
set_option maxHeartbeats 5000000 in
lemma theta_31_nat (g : GRH) (hu : 31 ≤ u) :
    0.99999 * exp u ≤ thetaN 1 (exp u) ∧ thetaN 1 (exp u) ≤ 1.00001 * exp u := by
  have he : (5300000:ℝ) ≤ exp (31/2) := by
    simpa only [Nat.cast_ofNat] using SignedReflection.Reciprocal.S09.Ratio.root_cert 31 5300000 (by norm_num)
  have h₀ : rel 31 ≤ 0.0000073 := by
    rw [rel,neg_div, exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)]
    linarith only [he]
  have h₁ := (rel_decreasing (by norm_num) hu).trans h₀
  have h₂ : exp (u/2) * u^2 ≤ 0.0001825 * exp u := by
    rw [rel,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)] at h₁
    have hx : exp (u/2) * exp (u/2) = exp u := by rw [← exp_add,add_halves]
    linarith only [hx,mul_le_mul_of_nonneg_left h₁ (exp_pos (u/2)).le]
  have h₃ := abs_le.mp (psi_error g (by linarith : 9 ≤ u))
  have h₄ := psi_gap hu
  have h₅ := Chebyshev.theta_le_psi (exp u)
  have hψ : Chebyshev.psi (exp u) = psi (exp u) := by
    rw [psi,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),ArithmeticFunction.map_zero,zero_add]
    rfl
  rw [hψ] at h₄
  rw [hψ] at h₅
  obtain ⟨hl,hr⟩ := theta_delete 1 (by decide) (exp u)
  rw [Nat.cast_one,log_one,add_zero] at hr
  have h₆ : 961 * exp (u/2) ≤ exp (u/2) * u^2 := by
    rw [mul_comm 961]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (exp_pos _).le
  constructor <;> linarith only [hl,hr,h₃.1,h₃.2,h₂,h₄,h₅,h₆,exp_pos u]
lemma theta_31 (g : GRH) (hu : 31 ≤ u) (hx : exp u ≤ x) :
    0.99999 * x ≤ thetaN 1 x ∧ thetaN 1 x ≤ 1.00001 * x := by
  have hx₀ := (exp_pos _).trans_le hx
  have hlog := (le_log_iff_exp_le hx₀).mpr hx
  simpa only [exp_log hx₀] using theta_31_nat g (hu.trans hlog)
theorem theta_uniform (g : GRH) (hu : 33 ≤ u) (x : ℝ) (hx : exp (u-2) ≤ x) :
    0.99999*x ≤ thetaN 1 x ∧ thetaN 1 x ≤ 1.00001*x := by
  obtain ⟨hl,hr⟩ := theta_31 g (show 31 ≤ u-2 by linarith) hx
  constructor <;> linarith only [hl,hr]
end ChenTent.Late.Edge99
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Resolvent SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V)
open SignedReflection.Reciprocal.Clock (P)
open Real Targets
variable {M ξ A u : ℝ}
theorem t2_edge33 {v : ℝ} (g : GRH) (hu : 33 ≤ u) (huv : u ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 1/5000000 := by
  have he : (14500000:ℝ) ≤ exp (33/2) := by
    simpa only [Nat.cast_ofNat] using Ratio.root_cert 33 14500000 (by norm_num)
  have h := t2_thresholds g (by linarith : 13 ≤ u) huv (a:=33) (b:=33)
    (by norm_num) (by norm_num) hu (hu.trans huv) (by norm_num) (by norm_num) he he s hs
  exact h.trans (add_le_add le_rfl (by norm_num))
end SignedReflection.Reciprocal.S09
namespace ChenTent
namespace Late.Core.Chord
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
section
variable {u R a y w : ℝ} {S : Finset ℕ}
set_option maxHeartbeats 5000000 in
theorem mid_sum_edge (hθ : Theta u) (ha : Band a) (hu : 33 ≤ u) (hR : 0 < R)
    (hS : Slice a R (R-2.5*(a*R)) (R-2*(a*R)) S) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test u a R p) ≤ 0.4226/6*R := by
  have hu₀ : 0 < u := by linarith
  by_cases h : exp u ≤ R
  · have ha' := ha.pos
    have hc : a*R ≤ R/4 := by linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le]
    have hy : 0 ≤ R-2.5*(a*R) := by linarith
    have hw : 0 ≤ R-2*(a*R) := by linarith
    have hh := (sample_interval hy hw hS (H a) (fun x => (H_bounds a x).1) (fun _ e => e)
      (poly R (3*(a*R)) (-1)) (fun _ ht => H_poly_left ha' hR
        (by linarith only [ht,mul_pos ha' hR]))).trans (mid_price hθ (mul_pos ha' hR) hc h)
    have hj := (sample_interval hy hw hS (J a) (J_nonneg a) (fun _ e => J_zero e)
      (poly (R-4158/2773*(a*R)) (3*(a*R)-4158/2773*(a*R)) (-2.773)) (fun _ ht => J_poly_left ha' hR
        (by linarith only [ht,mul_pos ha' hR]))).trans (midJ_price hθ (mul_pos ha' hR) hc h)
    have h₁ : (∑ p ∈ S, H a (p/R)*thetaWeight 1 p) ≤ 0.4168/6*R := by
      apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
      linarith only [hh,mul_le_mul_of_nonneg_right hc (sq_nonneg (a*R)),
        mul_nonneg (sq_nonneg (a*R)) hR.le]
    have h₂ : (∑ p ∈ S, J a (p/R)*thetaWeight 1 p) ≤ 0.3762/6*R := by
      apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
      linarith only [hj,mul_le_mul_of_nonneg_right hc (sq_nonneg (a*R)),
        mul_nonneg (sq_nonneg (a*R)) hR.le]
    simp_rw [test,add_mul,div_mul_eq_mul_div (J _ _) _ (thetaWeight _ _)]
    rw [sum_add_distrib,←sum_div]
    refine (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ 2*u))).trans ?_
    rw [←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu hR.le,hR]
  rw [sum_eq_zero (fun p hp => test_zero ha hR ((not_le.mp h).trans (hs p hp)).le)]
  positivity
set_option maxHeartbeats 5000000 in
theorem far_sum_edge (hθ : Theta u) (ha : Band a) (hu : 33 ≤ u) (hR : 0 < R)
    (hS : Slice a R (R-1.5*(a*R)) (R-a*R) S) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test u a R p) ≤ 0.0841/6*R := by
  have hu₀ : 0 < u := by linarith
  by_cases h : exp u ≤ R
  · have ha' := ha.pos
    have hc : a*R ≤ R/4 := by linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le]
    have hy : 0 ≤ R-1.5*(a*R) := by linarith
    have hw : 0 ≤ R-a*R := by linarith
    have hh := (sample_interval hy hw hS (H a) (fun x => (H_bounds a x).1) (fun _ e => e)
      (poly R (a*R) 1) (fun _ ht => H_poly_right ha' hR
        (by linarith only [ht,mul_pos ha' hR]))).trans (far_price hθ (mul_pos ha' hR) hc h)
    have hj := (sample_interval hy hw hS (J a) (J_nonneg a) (fun _ e => J_zero e)
      (poly (R-808/1098*(a*R)) (a*R-808/1098*(a*R)) 1.098) (fun _ ht => J_poly_right ha' hR
        (by linarith only [ht,mul_pos ha' hR]))).trans (farJ_price hθ (mul_pos ha' hR) hc h)
    have h₁ : (∑ p ∈ S, H a (p/R)*thetaWeight 1 p) ≤ 0.0834/6*R := by
      apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
      linarith only [hh,mul_le_mul_of_nonneg_right hc (sq_nonneg (a*R)),
        mul_nonneg (sq_nonneg (a*R)) hR.le]
    have h₂ : (∑ p ∈ S, J a (p/R)*thetaWeight 1 p) ≤ 0.0411/6*R := by
      apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
      linarith only [hj,mul_le_mul_of_nonneg_right hc (sq_nonneg (a*R)),
        mul_nonneg (sq_nonneg (a*R)) hR.le]
    simp_rw [test,add_mul,div_mul_eq_mul_div (J _ _) _ (thetaWeight _ _)]
    rw [sum_add_distrib,←sum_div]
    refine (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ 2*u))).trans ?_
    rw [←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu hR.le,hR]
  rw [sum_eq_zero (fun p hp => test_zero ha hR ((not_le.mp h).trans (hs p hp)).le)]
  positivity
set_option maxHeartbeats 5000000 in
theorem half_sum_sharp_edge (hθ : Theta u) (ha : Band a) (hu : 33 ≤ u) (hR : 0 < R)
    (hS : Half a R S) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test u a R p) ≤ 0.4207/6*R := by
  have hu₀ : 0 < u := by linarith
  by_cases h : exp u ≤ R
  · have ha' := ha.pos
    have hc : a*R ≤ R/4 := by linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le]
    have hh := (half_slab ha hR hS (H a) (fun x => (H_bounds a x).1) (fun _ e => e)
      (poly R (a*R) 1) (fun _ => H_poly_right ha' hR)).trans (half_price hθ (mul_pos ha' hR) hc h)
    have hj := (half_slab ha hR hS (J a) (J_nonneg a) (fun _ e => J_zero e)
      (poly (R-808/1098*(a*R)) (a*R-808/1098*(a*R)) 1.098) (fun _ => J_poly_right ha' hR)).trans (halfJ_price hθ (mul_pos ha' hR) hc h)
    have h₁ : (∑ p ∈ S, H a (p/R)*thetaWeight 1 p) ≤ 0.4168/6*R := by
      apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
      linarith only [hh,mul_le_mul_of_nonneg_right hc (sq_nonneg (a*R)),
        mul_nonneg (sq_nonneg (a*R)) hR.le]
    have h₂ : (∑ p ∈ S, J a (p/R)*thetaWeight 1 p) ≤ 0.2556/6*R := by
      apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
      linarith only [hj,mul_le_mul_of_nonneg_right hc (sq_nonneg (a*R)),
        mul_nonneg (sq_nonneg (a*R)) hR.le]
    simp_rw [test,add_mul,div_mul_eq_mul_div (J _ _) _ (thetaWeight _ _)]
    rw [sum_add_distrib,←sum_div]
    refine (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ 2*u))).trans ?_
    rw [←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu hR.le,hR]
  rw [sum_eq_zero (fun p hp => test_zero ha hR ((not_le.mp h).trans (hs p hp)).le)]
  positivity
set_option maxHeartbeats 5000000 in
theorem three_quarter_sum_edge (hθ : Theta u) (ha : Band a) (hu : 33 ≤ u) (hR : 0 < R)
    (hc : ∀ p ∈ S, H a (p/R) ≠ 0 → R-2.5*(a*R) < p) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test u a R p) ≤ 0.8433/6*R := by
  let Z := fun p : ℕ => (p:ℝ) ≤ R-2*(a*R)
  have hm : Slice a R (R-2.5*(a*R)) (R-2*(a*R)) (S.filter Z) := by
    intro p hp hz
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    exact ⟨hc p hp hz,ht⟩
  have hn : Half a R (S.filter (fun p => ¬Z p)) :=
    fun _ h _ => not_le.mp (mem_filter.mp h).2
  rw [←sum_filter_add_sum_filter_not S Z]
  exact (add_le_add (mid_sum_edge hθ ha hu hR hm (fun p h => hs p (mem_filter.mp h).1))
    (half_sum_sharp_edge hθ ha hu hR hn (fun p h => hs p (mem_filter.mp h).1))).trans_eq (by ring)
end
section
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
variable {a u R d x y j : ℝ} {N q r p : ℕ} {S : Finset ℕ}
def four_edge (u b : ℝ) (r : ℕ) :=
  (if log r ≤ b-0.9807 then (full u-0.8433)*(1/(r:ℝ)) else 0) +
  (if log r ≤ b-0.693 then (0.8433-0.4207)*(1/(r:ℝ)) else 0) +
  (if log r ≤ b-0.4698 then (0.4207-0.0841)*(1/(r:ℝ)) else 0) +
  (if log r ≤ b-0.2876 then 0.0841*(1/(r:ℝ)) else 0)
set_option maxHeartbeats 5000000 in
theorem row_term_four_edge (hθ : Theta u) (ha : Band (alpha N)) (hu : 33 ≤ u)
    (hn : 0 < N) (hq : q.Prime) (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p)
    (hr : r.Prime) :
    (∑ s ∈ S, test u (alpha N) (scale N q r) s) ≤
      ((N:ℝ)/q)/6 * four_edge u (B (log N) q-u) r := by
  have hR := scale_pos hn hq hr
  have hlow : ∀ s ∈ S, exp u < (s:ℝ) := fun s h =>
    (lt_log_iff_exp_lt (by exact_mod_cast (hs s h).1.pos)).mp (hs s h).2
  have hlog {d : ℝ} (hd : B (log N) q-u-d < log r) (s : ℕ) (h : s ∈ S) :
      -d < log ((s:ℝ)/scale N q r) :=
    ratio_log hn hq hr (hs s h).1 hd (hs s h).2
  unfold four_edge
  by_cases h₁ : log r ≤ B (log N) q-u-0.9807
  · rw [ite_eq_left h₁,ite_eq_left (by linarith only [h₁]),ite_eq_left (by linarith only [h₁]),
      ite_eq_left (by linarith only [h₁])]
    refine (test_sum_general hθ ha (by linarith) hR S hlow).trans_eq ?_
    unfold full scale
    ring
  rw [ite_eq_right h₁,zero_add]
  by_cases h₂ : log r ≤ B (log N) q-u-0.693
  · rw [ite_eq_left h₂,ite_eq_left (by linarith only [h₂]),ite_eq_left (by linarith only [h₂])]
    refine (three_quarter_sum_edge hθ ha hu hR ?_ hlow).trans_eq ?_
    · intro p hp hz
      exact by_ratio hR (hlog (not_le.mp h₁) p hp)
        (show 1-2.5*alpha N ≤ 0.375025 by linarith only [ha.lo]) hz ha 12 17 (by decide) (by norm_num)
    unfold scale
    ring
  rw [ite_eq_right h₂,zero_add]
  by_cases h₃ : log r ≤ B (log N) q-u-0.4698
  · rw [ite_eq_left h₃,ite_eq_left (by linarith only [h₃])]
    refine (half_sum_sharp_edge hθ ha hu hR ?_ hlow).trans_eq ?_
    · intro p hp hz
      exact by_ratio hR (hlog (not_le.mp h₂) p hp)
        (show 1-2*alpha N ≤ 0.50002 by linarith only [ha.lo]) hz ha 1 1 (by decide) (by norm_num)
    unfold scale
    ring
  rw [ite_eq_right h₃,zero_add]
  by_cases h₄ : log r ≤ B (log N) q-u-0.2876
  · rw [ite_eq_left h₄]
    refine (far_sum_edge hθ ha hu hR ?_ hlow).trans_eq ?_
    · intro p hp hz
      exact ⟨by_ratio hR (hlog (not_le.mp h₃) p hp)
        (show 1-1.5*alpha N ≤ 0.625015 by linarith only [ha.lo]) hz ha 3 2 (by decide) (by norm_num),
        (first_nonzero ha hR hz).2.le⟩
    unfold scale
    ring
  rw [ite_eq_right h₄,mul_zero,no_support ha (hlog (not_le.mp h₄))]
end
section
variable {a b d k E : ℝ} {N : ℕ}
lemma large_nat_edge (hL : 99 ≤ log N) : 100000 ≤ N := by
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hL
    norm_num at hL
  have hh : 100000 ≤ (N:ℝ) := by
    calc
      _ ≤ (2:ℝ)^17 := by norm_num
      _ ≤ (exp 1)^17 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
      _ = _ := (exp_nat_mul 1 17).symm
      _ ≤ exp (log N) := exp_le_exp.mpr (by push_cast; linarith)
      _ = _ := exp_log (by positivity)
  exact_mod_cast hh
lemma log_posE_edge (hE : 0 ≤ E) (ha : 33 ≤ a) (hab : a ≤ b) : 0 ≤ log (b/a)+E := by
  have hx : 1 ≤ b/a := (one_le_div (by linarith : 0 < a)).mpr hab
  exact add_nonneg (log_nonneg hx) hE
lemma full_lower_edge (ha : 33 ≤ a) (hu : a ≤ 38) : 1.011 ≤ full a := by
  have : 0 < a := by linarith
  unfold full
  rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith
end
section
open SignedReflection.Reciprocal.Main (B scale)
section
variable {a b d k E : ℝ}
set_option maxHeartbeats 5000000 in
lemma cut_variable_edge (hE : 0 ≤ E) (ht2 : T2 a E)
    (ha : 33 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hk : 0 ≤ k) (hk' : k ≤ 33) (hc : k*(b/a)*(log (b/a)+E) ≤ 1)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ a < log p) :
    (∑ p ∈ cut S b d, 1/(p:ℝ)) ≤ (1-d*k/a)*(log (b/a)+E) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  by_cases h : a ≤ b-d
  · have ht : 0 < b-d := by linarith
    have h₁ : d*k/a * (log (b/a)+E) ≤ d/b := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ ha' hb']
      have h₂ := mul_le_mul_of_nonneg_left hc hd
      field_simp at h₂
      linarith only [h₂]
    have h₀ := log_le_sub_one_of_pos (div_pos ht hb')
    rw [log_div ht.ne' hb'.ne',sub_div,div_self hb'.ne'] at h₀
    have he : log ((b-d)/a) = log (b/a)+(log (b-d)-log b) := by
      rw [log_div ht.ne' ha'.ne',log_div hb'.ne' ha'.ne']
      ring
    apply le_trans _ (by linarith only [he,h₁,h₀] :
      log ((b-d)/a)+E ≤ (1-d*k/a)*(log (b/a)+E))
    apply ht2 h
    intro p hp
    obtain ⟨hp,h'⟩ := mem_filter.mp hp
    obtain ⟨hpr,hp'⟩ := hs p hp
    have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    exact ⟨hpr,(le_log_iff_exp_le hp₀).mp hp'.le,(log_le_iff_le_exp hp₀).mp h'⟩
  have ht : cut S b d = ∅ := by
    apply filter_eq_empty_iff.mpr
    exact fun p hp hl => h ((hs p hp).2.le.trans hl)
  rw [ht,sum_empty]
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one ha').mpr
    ((mul_le_of_le_one_left hk hd').trans (hk'.trans ha)))) (log_posE_edge hE ha hab)
def priceAt_edge (a k : ℝ) := 1.00012+(0.416882-0.639*k)/a
lemma balance_variable_edge (ha : 33 ≤ a) (hu : a ≤ 38) (hk : 0 ≤ k) :
    (full a - 0.8433)*(1-0.9807*k/a) + (0.8433-0.4207)*(1-0.693*k/a) +
      (0.4207-0.0841)*(1-0.4698*k/a) + 0.0841*(1-0.2876*k/a) ≤ priceAt_edge a k := by
  have h : 0 < a := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (full_lower_edge ha hu) (show 0 ≤ k/a by positivity)
  apply le_trans (b:=full a-0.639*k/a)
  · simp only [div_eq_mul_inv] at h₁ ⊢
    linarith only [h₁,show 0 ≤ k*a⁻¹ by positivity]
  exact le_of_eq (by unfold full priceAt_edge; ring)
set_option maxHeartbeats 5000000 in
theorem four_variable_edge (hE : 0 ≤ E) (ht2 : T2 a E)
    (ha : 33 ≤ a) (hu : a ≤ 38) (hb : a ≤ b)
    (hk : 0 ≤ k) (hk' : k ≤ 33) (hc : k*(b/a)*(log (b/a)+E) ≤ 1)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ a < log p) :
    (∑ r ∈ S, four_edge a b r) ≤ priceAt_edge a k * (log (b/a)+E) := by
  have h₁ := cut_variable_edge (d:=0.9807) hE ht2 ha hb (by norm_num) (by norm_num) hk hk' hc S hs
  have h₂ := cut_variable_edge (d:=0.693) hE ht2 ha hb (by norm_num) (by norm_num) hk hk' hc S hs
  have h₃ := cut_variable_edge (d:=0.4698) hE ht2 ha hb (by norm_num) (by norm_num) hk hk' hc S hs
  have h₄ := cut_variable_edge (d:=0.2876) hE ht2 ha hb (by norm_num) (by norm_num) hk hk' hc S hs
  have h := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ full a-0.8433 by linarith only [full_lower_edge ha hu]))
    (mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 0.8433-0.4207 by norm_num)))
    (mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ 0.4207-0.0841 by norm_num)))
    (mul_le_mul_of_nonneg_left h₄ (show (0:ℝ) ≤ 0.0841 by norm_num))
  unfold cut at h
  rw [mul_sum,mul_sum,mul_sum,mul_sum,sum_filter,sum_filter,sum_filter,sum_filter] at h
  unfold four_edge
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  refine h.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (balance_variable_edge ha hu hk) (log_posE_edge hE ha hb)]
end
section
variable {E : ℝ} {N q : ℕ}
set_option maxHeartbeats 5000000 in
theorem row_cut_edge (hθ : Theta (A (log N))) (hE : 0 ≤ E)
    (ht2 : T2 (A (log N)) E) (hn : 0 < N) (hL : 99 ≤ log N) (hU : log N ≤ 114)
    (hq : q.Prime) (hlog : log q ≤ log N / 3)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 33)
    (hc : k*((B (log N) q-A (log N))/A (log N))*
      (log ((B (log N) q-A (log N))/A (log N))+E) ≤ 1) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ A (log N) < log p) :
    (∑ r ∈ S, ∑ s ∈ S, test (A (log N)) (alpha N) (scale N q r) s) ≤
      priceAt_edge (A (log N)) k/6 * ((N:ℝ)/q) * (log ((B (log N) q - A (log N))/A (log N)) + E) := by
  let u := A (log N)
  let b := B (log N) q - u
  have ha := band (large_nat_edge hL)
  have hu : 33 ≤ u := by unfold u A; linarith
  have hu' : u ≤ 38 := by unfold u A; linarith
  have hb : u ≤ b := by unfold b B u A; linarith
  have ht := four_variable_edge hE ht2 hu hu' hb hk hk' hc S hs
  have h := sum_le_sum (s:=S) (fun r hr => row_term_four_edge hθ ha hu hn hq hs (hs r hr).1)
  rw [←mul_sum] at h
  exact (h.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq (by unfold b u; ring)
end
end
end Late.Core.Chord
namespace Cut99
open ChenTent.Medium (num edge start finish)
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s H P : ℕ} {L : ℝ}
section
def est (i : ℕ) := logval 1000 (2000-num i) + up D 5000000
def steps (i : ℕ) := min 33000 (1000000*D / ((2000-num i)*est i))
def coeff (H i : ℕ) := H*1000120 + 416882 - 639*steps i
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
     639*steps i ≤ H*1000120 + 416882 ∧ raw H (i+1) ≤ raw H i)) &&
    decide (((List.range 733).map (cost H)).sum + raw H 0 * up D 500 ≤ P*H*D^2)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert34 : fits 34 547761 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert35 : fits 35 548182 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert36 : fits 36 548580 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert37 : fits 37 548957 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert38 : fits 38 549314 = true := by decide +kernel
def t (H : ℕ) :=
  if H ≤ 102 then 34 else if H ≤ 105 then 35 else if H ≤ 108 then 36 else
    if H ≤ 111 then 37 else 38
def fullPrice (H : ℕ) :=
  if H ≤ 102 then 547761 else if H ≤ 105 then 548182 else if H ≤ 108 then 548580 else
    if H ≤ 111 then 548957 else 549314
def rebate (H j : ℕ) :=
  ((List.range j).map (cost (t H))).sum / (t H*D^2)
theorem fit_at (H : ℕ) : fits (t H) (fullPrice H) = true := by
  unfold t fullPrice
  split_ifs
  · exact cert34
  · exact cert35
  · exact cert36
  · exact cert37
  · exact cert38
theorem t_pos (H : ℕ) : 0 < t H := by unfold t; split_ifs <;> decide
theorem t_bound (hh : L ≤ 114) (hH : L ≤ H) : L/3 ≤ t H := by
  unfold t
  split_ifs with h102 h105 h108 h111 <;> push_cast
  · have : (H:ℝ) ≤ 102 := by exact_mod_cast h102
    linarith
  · have : (H:ℝ) ≤ 105 := by exact_mod_cast h105
    linarith
  · have : (H:ℝ) ≤ 108 := by exact_mod_cast h108
    linarith
  · have : (H:ℝ) ≤ 111 := by exact_mod_cast h111
    linarith
  · linarith
end
section
lemma valid (hf : fits H P = true) (hi : i < 733) :
    1000 ≤ steps i ∧ steps i ≤ 33000 ∧ steps i*((2000-num i)*est i) ≤ 1000000*D ∧
    639*steps i ≤ H*1000120 + 416882 ∧ raw H (i+1) ≤ raw H i := by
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
open ChenTent.Late.Core.Chord (priceAt_edge)
def saving (i : ℕ) := (steps i:ℝ)/1000
set_option maxHeartbeats 5000000 in
lemma fee (hf : fits H P = true) (hi : i < 733) {u : ℝ}
    (hu : 33 ≤ u) (hmax : u ≤ H) :
    0 ≤ saving i ∧ saving i ≤ 33 ∧ priceAt_edge u (saving i) ≤ (coeff H i:ℝ)/(H*1000000) := by
  obtain ⟨h₁,h₂,_,h₃,_⟩ := valid hf hi
  have ht : (1000:ℝ) ≤ steps i := by exact_mod_cast h₁
  have ht' : (steps i:ℝ) ≤ 33000 := by exact_mod_cast h₂
  have h : 0 < (H:ℝ) := by linarith
  have h' : 0 < u := by linarith
  unfold saving priceAt_edge
  refine ⟨by positivity, by linarith, ?_⟩
  rw [coeff, Nat.cast_sub h₃]
  push_cast
  apply le_trans (b:=1.00012 + (0.416882 - 0.639*((steps i:ℝ)/1000))/H)
  · apply add_le_add le_rfl
    rw [div_le_div_iff₀ h' h]
    exact mul_le_mul_of_nonpos_left hmax (by linarith)
  exact le_of_eq (by field_simp; ring)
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
    priceAt_edge (L/3) (saving i) * unit L q ≤ rate H i * (1/(q:ℝ)) := by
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
end Cut99
namespace Late.Edge99
open ChenTent.Cut99 (unit)
open ChenTent.Late.Core (A)
open ChenTent.Late.Core.Chord (row_cut_edge priceAt_edge)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
set_option maxHeartbeats 5000000 in
theorem per_prime (g : GRH) (hn : 0 < N) (hL : 99 ≤ log N) (hU : log N ≤ 114)
    (hq : q.Prime) (hl : log q ≤ log N/3)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 33)
    (hc : k*((B (log N) q-A (log N))/A (log N))*
      (log ((B (log N) q-A (log N))/A (log N))+1/5000000) ≤ 1) (d : Cell)
    (hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p) :
    log N / 4 * longMass d N q ≤
      (N:ℝ)/12 * (priceAt_edge (A (log N)) k * unit (log N) q) := by
  have hb : 0 < B (log N) q := by unfold B; linarith
  have hu : 33 ≤ A (log N) := by unfold A; linarith only [hL]
  have ha : 0 < A (log N) := by linarith only [hu]
  have hs₀ : ∀ p ∈ d.long, A (log N) ≤ log p := fun p hp => (hs p hp).2.le
  have he : B (log N) q * longMass d N q ≤
      2 * ∑ r ∈ d.long, ∑ s ∈ d.long, Core.Chord.test (A (log N)) (alpha N) (scale N q r) s := by
    unfold longMass
    simp only [mul_sum]
    have h := sum_le_sum (s := d.long) fun r hr => sum_le_sum (s := d.long) fun s h =>
      Core.Chord.symmetric d (band (Core.Chord.large_nat_edge (N:=N) (by linarith only [hL]))) hn hq hb.le ha (hs r hr).1 (hs s h).1 (hs₀ r hr) (hs₀ s h)
    simp only [sum_add_distrib] at h
    have ht : (∑ r ∈ d.long, ∑ s ∈ d.long, Core.Chord.test (A (log N)) (alpha N) (scale N q s) r) =
        ∑ r ∈ d.long, ∑ s ∈ d.long, Core.Chord.test (A (log N)) (alpha N) (scale N q r) s := sum_comm
    rw [ht,← two_mul] at h
    simpa only [mul_sum] using h
  have hrow := row_cut_edge (E:=1/5000000) (theta_uniform g (by linarith only [hu]))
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
end Late.Edge99
namespace Cut99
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
set_option maxHeartbeats 5000000 in
lemma edge_pos (g : GRH) (hL : 99 ≤ L)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ max 9.875 (edge L j) < log p)
    (i : ℕ) (hi : j ≤ i) : 0 ≤ room L S j i := by
  have h₀ : 0 < L := by linarith
  have hj : 0 < edge L j := by unfold edge num; positivity
  have hv : edge L j ≤ edge L i := monotone_nat_of_le_succ (fun k => inc k hL) hi
  by_cases hs₀ : max 9.875 (edge L j) ≤ edge L i
  · have hh := SignedReflection.Reciprocal.S09.t2_grid g (le_max_left _ _) hs₀ (under L S i)
      (fun p hp => by
        obtain ⟨hm,hu⟩ := mem_filter.mp hp
        obtain ⟨hpr,hp'⟩ := hs p hm
        have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
        exact ⟨hpr,(le_log_iff_exp_le h₁).mp hp'.le,(log_le_iff_le_exp h₁).mp hu⟩)
    have hlo := log_le_log (div_pos (hj.trans_le hv)
      (hj.trans_le (le_max_right 9.875 _))) (div_le_div_of_nonneg_left
        (hj.trans_le hv).le hj (le_max_right _ _))
    unfold room mass
    linarith only [hh,hlo]
  · have he : under L S i = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp hh
      exact hs₀ ((hs p hp).2.le.trans hh)
    have hz := log_nonneg ((one_le_div hj).mpr hv)
    unfold room mass
    rw [he,sum_empty]
    linarith only [hz]
theorem rates_le (hf : fits H P = true) (hj : j ≤ 733) : rate H j ≤ rate H 0 := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (rates hf hj).trans (ih (by omega))
set_option maxHeartbeats 5000000 in
lemma edge_step (hw : Local L S w H) (hf : fits H P = true) (g : GRH)
    (hL : 99 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ max 9.875 (edge L j) < log p)
    (k : ℕ) (ha : j ≤ k) (hk : k ≤ 733) :
    target w L S k + rate H k * room L S j k + ∑ i ∈ range j, charge H i ≤
      rate H 0 * 0.002 + ∑ i ∈ range k, charge H i := by
  induction k, ha using Nat.le_induction with
  | base =>
    have he : under L S j = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp hh
      exact ((le_max_right _ _).trans_lt (hs p hp).2).not_ge hh
    have h₀ : 0 < L := by linarith
    have hh : edge L j ≠ 0 := by unfold edge num; positivity
    simp only [target,room,mass,he,sum_empty,div_self hh,log_one,zero_add,sub_zero]
    exact add_le_add (mul_le_mul_of_nonneg_right (rates_le hf hk) (by norm_num)) le_rfl
  | succ k ha ih =>
    have hi : k < 733 := hk
    have h₀ := mul_le_mul_of_nonneg_right (rates hf hi) (edge_pos g hL hs (k+1) (by omega))
    apply le_trans (add_le_add (add_le_add le_rfl h₀) le_rfl)
    conv_rhs => rw [sum_range_succ]
    have h₁ := ih hi.le
    unfold room at h₁ ⊢
    linarith only [h₁,box_sum hw hL hi,delta (j:=j) H hL k]
set_option maxHeartbeats 5000000 in
theorem edge_grid (hw : Local L S w (t H)) (hj : j ≤ 733)
    (g : GRH) (hL : 99 ≤ L)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ max 9.875 (edge L j) < log p ∧ log p ≤ L/3) :
    ∑ q ∈ S, w q ≤ ((fullPrice H:ℝ)-rebate H j)/1000000 := by
  have hf := fit_at H
  have hh := t_pos H
  have hr : ∀ p ∈ S, Nat.Prime p ∧ max 9.875 (edge L j) < log p :=
    fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩
  have htt : under L S 733 = S := by
    rw [under,finish]
    exact filter_true_of_mem fun p hp => (hs p hp).2.2
  have hm := (edge_step hw hf g hL hr 733 hj le_rfl).trans (price hf hh)
  have h := mul_nonneg (rate_pos (t H) 733) (edge_pos g hL hr 733 hj)
  have hreb : rebate H j * (t H*D^2) ≤ ((List.range j).map (cost (t H))).sum :=
    Nat.div_mul_le_self _ _
  have hb : (rebate H j:ℝ)/1000000 ≤ ∑ i ∈ range j, charge (t H) i := by
    rw [show ∑ i ∈ range j, charge (t H) i =
        (((List.range j).map (cost (t H))).sum:ℝ) / ((t H:ℝ)*1000000*D^2) from
      Medium.eq_cost_any (cost (t H)) _ _]
    apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hreb) (by positivity))
    push_cast
    have hD := D_pos
    exact le_of_eq (by field_simp)
  rw [target,htt] at hm
  linarith only [hm,h,hb]
end
end Cut99
namespace Late.Edge99
open ChenTent.Cut99
open ChenTent.Medium (edge)
open ChenTent.Late.Core (A)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s H j : ℕ}
section
def priceCode (H j : ℕ) : ℕ := (fullPrice H - rebate H j + 19)/20
def feeAt (H j : ℕ) : ℝ := priceCode H j / 100000
lemma fee_bound (H j : ℕ) :
    ((fullPrice H:ℝ) - rebate H j)/2000000 ≤ feeAt H j := by
  have h : fullPrice H ≤ rebate H j + 20*priceCode H j := by
    unfold priceCode
    omega
  have h' : (fullPrice H:ℝ) ≤ rebate H j + 20*(priceCode H j:ℝ) := by exact_mod_cast h
  unfold feeAt
  linarith only [h']
theorem short_interval (d : Cell) (hb : d.b = log N)
    (hz : max 9.875 (edge (log N) j) ≤ d.Z) (hy : log N/3 ≤ d.Y)
    (hq : q ∈ d.short N) :
    Nat.Prime q ∧ max 9.875 (edge (log N) j) < log q ∧ log q ≤ log N/3 := by
  rw [short,Q] at hq
  obtain ⟨hr,hpr,hz',-⟩ := mem_filter.mp hq
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hpr.pos
  have hu := (log_le_iff_le_exp hq₀).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans
      (Nat.floor_le (exp_pos _).le))
  exact ⟨hpr,hz.trans_lt ((lt_log_iff_exp_lt hq₀).mpr hz'),by linarith only [hu,hb,hy]⟩
set_option maxHeartbeats 5000000 in
theorem edge_price (g : GRH) (hL : 99 ≤ log N) (hU : log N ≤ 114) (h : log N ≤ H)
    (d : Cell) (hb : d.b = log N) (hz₀ : 9.875 ≤ d.Z) (hc : j ≤ 733)
    (hz : edge (log N) j ≤ d.Z) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * feeAt H j := by
  have hn : 0 < N := by have := Core.Chord.large_nat_edge (N:=N) hL; omega
  have hf := fit_at H
  have hmax := t_bound hU h
  have hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p := by
    intro p hp
    obtain ⟨_,hpr,hlo,-⟩ := mem_filter.mp hp
    exact ⟨hpr,hy.trans_lt hlo⟩
  have hy' : log N/3 ≤ d.Y := by linarith only [hy,d.hpos]
  have hshort : ∀ q ∈ d.short N, Nat.Prime q ∧ max 9.875 (edge (log N) j) < log q ∧ log q ≤ log N/3 :=
    fun _ hq => short_interval d hb (max_le hz₀ hz) hy' hq
  let w := fun q => log N / 4 * longMass d N q / ((N:ℝ)/12)
  have hN : (0:ℝ) < N := by positivity
  have hw : Local (log N) (d.short N) w (t H) := by
    intro q hq i hi hlu hhu
    have ha : 33 ≤ log N / 3 := by linarith
    obtain ⟨hk,hk',-⟩ := fee hf hi ha hmax
    obtain ⟨hc,hw⟩ := box hf ha hmax hi hlu hhu
    unfold w
    rw [div_le_iff₀ (by positivity),mul_comm _ ((N:ℝ)/12)]
    exact (per_prime g hn hL hU (hshort q hq).1 (hshort q hq).2.2 hk hk' hc d hs).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have h₁ := edge_grid hw hc g hL hshort
  have he : d.tL N (fun _ => 1) = ∑ q ∈ d.short N, log N / 4 * longMass d N q := by
    rw [tL_eq,hb,mul_sum]
    simp only [longMass,Nat.cast_mul,mul_one]
  unfold w at h₁
  rw [←sum_div,div_le_iff₀ (by positivity),←he] at h₁
  apply le_trans _ (mul_le_mul_of_nonneg_left (fee_bound H j)
    (show 0 ≤ (N:ℝ)/6 by positivity))
  linarith only [h₁]
end
section
open SpectralChen.Intervals
lemma rebate_mono (H : ℕ) : Monotone (rebate H) := by
  apply monotone_nat_of_le_succ
  intro i
  unfold rebate
  apply Nat.div_le_div_right
  rw [List.range_succ,List.map_append,List.sum_append]
  exact Nat.le_add_right _ _
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma rebate_cap (H : ℕ) : rebate H 33 ≤ 80000 := by
  unfold rebate t
  split_ifs <;> decide +kernel
theorem feeAt_pos (H : ℕ) {j : ℕ} (hj : j ≤ 33) : 0.20 ≤ feeAt H j := by
  have hreb := (rebate_mono H hj).trans (rebate_cap H)
  have ht : 547761 ≤ fullPrice H := by unfold fullPrice; split_ifs <;> decide
  have ht' : 547761 ≤ (fullPrice H:ℝ) := by exact_mod_cast ht
  have hr' : (rebate H j:ℝ) ≤ 80000 := by exact_mod_cast hreb
  linarith only [fee_bound H j,ht',hr']
private theorem short_direct {X : ℝ} (d : Cell) (hb : d.b = log N)
    (hz : X ≤ d.Z) (hy : log N/3 ≤ d.Y)
    (hq : q ∈ d.short N) :
    Nat.Prime q ∧ X < log q ∧ log q ≤ log N/3 := by
  rw [short,Q] at hq
  obtain ⟨hr,hpr,hz',-⟩ := mem_filter.mp hq
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hpr.pos
  have hu := (log_le_iff_le_exp hq₀).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans
      (Nat.floor_le (exp_pos _).le))
  exact ⟨hpr,hz.trans_lt ((lt_log_iff_exp_lt hq₀).mpr hz'),by linarith only [hu,hb,hy]⟩
set_option maxHeartbeats 5000000 in
theorem short_mass_at (g : GRH) (d : Cell) (hb : d.b = log N) (hL : 99 ≤ log N)
    (hz₀ : 9.875 ≤ d.Z) {x : ℝ} (hz : x*log N ≤ d.Z) (hy : log N/3 ≤ d.Y)
    {W : ℝ} (hx : 0 < x) (hx' : x ≤ 1/3)
    (hw : 1/(3*x) ≤ exp (W-0.002)) :
    Fourier.mass (d.short N) ≤ W := by
  have h₀ : 0 < log N := by linarith
  have h₁ : max 9.875 (x*log N) ≤ log N/3 :=
    max_le (by linarith) (by linarith only [mul_le_mul_of_nonneg_right hx' h₀.le])
  have h₂ := S09.t2_grid g (le_max_left _ _) h₁
    (d.short N) (by
      intro p hp
      obtain ⟨hpr,hz',hu⟩ := short_direct d hb (max_le hz₀ hz) hy hp
      have hp₀ : (0:ℝ) < p := by exact_mod_cast hpr.pos
      exact ⟨hpr,((lt_log_iff_exp_lt hp₀).mp hz').le,(log_le_iff_le_exp hp₀).mp hu⟩)
  have h₃ : log (log N/3 / max 9.875 (x*log N)) ≤ W-0.002 := by
    rw [log_le_iff_le_exp (by positivity)]
    apply le_trans _ hw
    apply le_trans (div_le_div_of_nonneg_left (show 0 ≤ log N/3 by positivity)
      (show 0 < x*log N by positivity) (le_max_right _ _))
    exact le_of_eq (by field_simp)
  unfold Fourier.mass
  linarith only [h₂,h₃]
theorem short_mass (g : GRH) (d : Cell) (hb : d.b = log N) (hL : 99 ≤ log N)
    (hz₀ : 9.875 ≤ d.Z) (hz : 0.091*log N ≤ d.Z) (hy : log N/3 ≤ d.Y) :
    Fourier.mass (d.short N) ≤ 1.301 := by
  apply short_mass_at g d hb hL hz₀ hz hy (by norm_num) (by norm_num)
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.301-0.002) 10)
  norm_num [Finset.sum_range_succ,Nat.factorial]
theorem short_mass_290 (g : GRH) (d : Cell) (hb : d.b = log N) (hL : 99 ≤ log N)
    (hz₀ : 9.875 ≤ d.Z) (hz : (290/3000)*log N ≤ d.Z) (hy : log N/3 ≤ d.Y) :
    Fourier.mass (d.short N) ≤ 1.240 := by
  apply short_mass_at g d hb hL hz₀ hz hy (by norm_num) (by norm_num)
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.240-0.002) 10)
  norm_num [Finset.sum_range_succ,Nat.factorial]
theorem short_mass_296 (g : GRH) (d : Cell) (hb : d.b = log N) (hL : 99 ≤ log N)
    (hz₀ : 9.875 ≤ d.Z) (hz : (296/3000)*log N ≤ d.Z) (hy : log N/3 ≤ d.Y) :
    Fourier.mass (d.short N) ≤ 1.220 := by
  apply short_mass_at g d hb hL hz₀ hz hy (by norm_num) (by norm_num)
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.220-0.002) 10)
  norm_num [Finset.sum_range_succ,Nat.factorial]
end
end Late.Edge99
end ChenTent
namespace SpectralChen.Resolvent.Finite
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
theorem cut_triple99 {κ : ℝ} (hn : 4 ≤ N) (hL : 99 ≤ log N)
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
namespace Central4
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset
def hyp (a b : ℝ) := √(a^2 + b^2)
theorem hyp_pos (a b : ℝ) : 0 ≤ hyp a b := sqrt_nonneg _
theorem hyp_mono {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : a ≤ x) (hby : b ≤ y) : hyp a b ≤ hyp x y :=
  sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ ha hax _) (pow_le_pow_left₀ hb hby _))
theorem mul_hyp {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) :
    t * hyp a b = hyp (t*a) (t*b) := by
  rw [hyp,hyp,mul_pow,mul_pow,←mul_add,sqrt_mul (sq_nonneg _),sqrt_sq ht]
def kernel (c : Cell) (N : ℕ) (H S u : ℝ) (d : ℕ) :=
  (3*H/(2*√(N:ℝ))) * Central3.moment u * hyp (√S) (√(2*exp (c.b-2*c.Y)/d))
def debit (H S G m u y : ℝ) :=
  1.00001 * (1.5 * H / m * Central3.moment u) * hyp (√S*exp (-y)) (√2 * exp (-(G+y)/2))
variable {c : Cell} {N d : ℕ} {H G S M m t u : ℝ}
set_option maxHeartbeats 5000000 in
theorem kernel_cost (c : Cell) (N : ℕ) (S : ℝ) (hH : 0 ≤ H) (hu : 0 ≤ u) :
    ModulusCost (kernel c N H S u) := by
  have h := Central3.moment_nonneg hu
  have hb : 0 ≤ 3*H / (2*√(N:ℝ)) * Central3.moment u := by positivity
  have hr (p d : ℕ) : √(2*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ)) =
      √(2*exp (c.b-2*c.Y)/d) / √p := by
    have he : 2*exp (c.b-2*c.Y)/(↑(p*d:ℕ):ℝ) = (2*exp (c.b-2*c.Y)/d)/p := by
      simp [Nat.cast_mul,div_eq_mul_inv,mul_assoc]
    rw [he,Real.sqrt_div (by positivity)]
  constructor
  · intro d
    unfold kernel hyp
    positivity
  · intro p d hp
    have hp' : 1 ≤ √p := one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ p by omega))
    unfold kernel
    rw [hr]
    apply mul_le_mul_of_nonneg_left _ hb
    exact hyp_mono (sqrt_nonneg _) (by positivity) le_rfl (div_le_self (sqrt_nonneg _) hp')
  · intro p d hp
    unfold kernel
    rw [hr,mul_left_comm (g p)]
    apply mul_le_mul_of_nonneg_left _ hb
    have hg := mul_le_mul_of_nonneg_right (pay_root hp) (sqrt_nonneg (2*exp (c.b-2*c.Y)/d))
    rw [one_div,inv_mul_eq_div] at hg
    rw [mul_hyp (g_pos hp).1.le]
    exact hyp_mono (mul_nonneg (g_pos hp).1.le (sqrt_nonneg _))
      (mul_nonneg (g_pos hp).1.le (sqrt_nonneg _))
      (mul_le_of_le_one_left (sqrt_nonneg _) (g_pos hp).2.le) hg
set_option maxHeartbeats 5000000 in
theorem kernel_payment {y : ℝ} (hn : 0 < N) (hd : 0 < d) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (ht : t ≤ log N/2) (hm : 0 < m) (hM : m ≤ M)
    (hg : G ≤ t-c.b+2*c.Y) (hk : y ≤ t-log d) :
    1.00001 * (d * kernel c N H S u d / M) ≤ debit H S G m u y := by
  obtain ⟨ha,hb⟩ := root_saving hn hd ht hg hk
  have hV := Central3.moment_nonneg hu
  have hmul : (d/√(N:ℝ)) * hyp (√S) (√(2*exp (c.b-2*c.Y)/d)) ≤
      hyp (√S*exp (-y)) (√2 * exp (-(G+y)/2)) := by
    rw [mul_hyp (by positivity),mul_div_assoc 2 (exp _),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    apply hyp_mono (by positivity) (by positivity)
    · rw [mul_comm _ (√S)]
      exact mul_le_mul_of_nonneg_left ha (sqrt_nonneg S)
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hb (sqrt_nonneg _)
  have hc := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (show 0 ≤ 1.5*H by positivity) hm hM) hV
  unfold debit kernel
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hmul
    (mul_nonneg (by positivity) (hyp_pos _ _)) (by positivity))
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
  have hcost : c.cost N d ≤ hyp (√S) (√(2*exp ((spacedCell c).b-2*(spacedCell c).Y)/d)) := by
    unfold hyp Cell.cost
    rw [sq_sqrt hS',sq_sqrt (by positivity)]
    exact sqrt_le_sqrt (add_le_add hS (div_le_div_of_nonneg_right hsp (by positivity)))
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * Central3.moment u * c.cost N d
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    unfold Central3.moment
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₃ := Central3.moment_nonneg hu
  exact mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) h₃)
    hcost h₁ (by positivity)
end Central4
end SpectralChen.Resolvent.Finite
namespace SignedReflection.Reciprocal.S09
namespace Inset.InsetExtend155
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨155,161,32,2577,1557344751144715,6305039478318696,6348,256,5328730941332315,26287133091⟩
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
def p306:CPX p:=by
 have h:=prep p288 18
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
def q544:CPX q:=by
 have h:=prep q512 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q576:CPX q:=by
 have h:=prep q544 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q591:CPX q:=by
 have h:=prep q576 15
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 11 19840 0x2802d702002d602802d402002d302002d10200ad001802cf02002ce01802cd01802cc01802cb
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 459 744 true block0 :=
  restart p288.ok q544.ok (by decide +kernel)
def block1:=openRows 9 20176 0x4002e803002e603002e403002e203002e003002de02802dc0280adb03002d9
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 459 744 true block1 :=
  restart p288.ok q576.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 459 744 true table = true :=
  (b0.join b1).entire p306.ok q591.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end Inset.InsetExtend155
namespace Finer
namespace FinerExtend136
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨136,138,32,2209,1515292389624143,5859183115209017,6568,256,5136868199044128,17105363742⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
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
def p224:CPX p:=by
 have h:=prep p192 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p249:CPX p:=by
 have h:=prep p224 25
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
def q476:CPX q:=by
 have h:=prep q448 28
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 19 17408 0x1a027501242740120a73012427301242720120a71012427100a4270012027000a426f012426f00a426e012026e00a426d012426d00a026c012026c00a426b00a426b
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 402 629 true block0 :=
  restart p224.ok q448.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 402 629 true table = true :=
  b0.entire p249.ok q476.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end FinerExtend136
namespace FinerExtend141
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨141,142,32,2273,1516587174517012,5859183115209017,6779,256,5136868199044128,11328058584⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hn : (normal setup).valid = true := by decide +kernel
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
def p261:CPX p:=by
 have h:=prep p256 5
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
def q480:CPX q:=by
 have h:=prep q448 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q496:CPX q:=by
 have h:=prep q480 16
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 5 18048 0x1a4a890224a8801a428701a428601a4285
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 414 649 true block0 :=
  restart p256.ok q480.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 414 649 true table = true :=
  b0.entire p261.ok q496.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end FinerExtend141
end Finer
end SignedReflection.Reciprocal.S09
end
