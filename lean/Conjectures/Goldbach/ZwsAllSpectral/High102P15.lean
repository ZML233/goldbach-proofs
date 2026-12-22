import Conjectures.Goldbach.ZwsAllSpectral.High102P14

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Central5
section
open Central3 (Plan)
open Lanes Real SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
variable {z : OpeningGroup} {P J : List ℕ} {N : ℕ} {t key ξ C M : ℝ} {c : Cell}
set_option maxHeartbeats 5000000 in
theorem reflected_plan (hv : z.valid = true)
    (htab : checkTables z.K z.n = true) (h : verified z true = true)
    (hs : MidInput c N P C M) (hz : 5 ≤ c.z)
    (r : Plan c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.007 (initial z true)) := by
  have hc := hs.finite_product_cap (key:=key)
  have hp : Ready z true (fast z.K z.n) (slow z.K z.n) (tReflectedSample c N P key C)
      (M/0.2814) t 1.007 (13*z.H) (P ++ seven) := by
    refine ⟨hv,tables_spec htab,hc.coeff,by linarith only [r.time,r.within,r.height],hc.odd,
      hc.cap_bound,by norm_num,OpeningGroup.cap_le true,(z.seed_val true).symm.le,
      hs.product_seed r.height,?_⟩
    intro K I A k he' ha hk hi hj hh
    have ho : ∀ p ∈ I, 3 ≤ p := fun p hm => hc.odd p (by rw [he']; exact List.mem_append_right _ hm)
    have hu := Central4.time_credit (tables_spec htab).pos hj hh
    by_cases hI : I = I.dropLast.dropLast ++ [5,3]
    · obtain ⟨L,rfl⟩ : ∃ L, I = L ++ [5,3] := ⟨_,hI⟩
      exact (bound hs hz r he' ha hk hu).trans (digit_price hv (tables_spec htab) ho hi)
    · have heq : digit z I = Central4.digit z I := ite_eq_right hI
      rw [heq]
      exact (Central4.bound hs r he' ha hk hu).trans
        (Central4.digit_price hv (tables_spec htab) ho hi)
  simp only [verified,Bool.and_eq_true] at h
  exact hp.replay_ok he h.1.1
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
    hodd hc (view_valid _ hL _) (Central5.antitone hi hL)
    (fun p _ => shift_time hK p) (shift_sorted_base hZ _) hguard
    (transport_mass_base G hh hK hZ he hR) (by positivity) ht
  rw [← Lanes.split_base hZ] at h'
  exact h'
end
end SpectralChen.Resolvent.Finite.Central5
namespace SignedReflection.Reciprocal.S09.FiveCell
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def ratioFee (b : Bool) : ℝ := if b then 1.00116 else 1.00090
def scaler (b : Bool) (N : ℕ) (c : Cell) := if b then scaleLow N c else scaleLow N c
def normal (z : OpeningGroup) : OpeningGroup := { z with G := z.G-824, b := 6*z.b }
def priceCode (b : Bool) (H : ℕ) :=
  if b then (if H ≤ 114 then ChenTent.Late.Edge99.priceCode H 7 else ChenTent.Late.Edge.priceCode H) else ChenTent.Late.Edge99.priceCode H 29
def feeAt (b : Bool) (H : ℕ) : ℝ := priceCode b H / 100000
def allowance (b : Bool) : ℝ := (if b then (1301:ℕ) else 1220)/ (1000:ℝ)
lemma feeAt_pos (b : Bool) (H : ℕ) : 0.20 ≤ feeAt b H := by
  cases b
  · simp only [feeAt,priceCode,Bool.false_eq_true,ite_false]
    exact ChenTent.Late.Edge99.feeAt_pos H (j:=29) (by decide)
  · simp only [feeAt,priceCode,ite_true]
    split
    · exact ChenTent.Late.Edge99.feeAt_pos H (j:=7) (by decide)
    exact ChenTent.Late.Edge.feeAt_pos H
lemma fee_pos (b : Bool) (H : ℕ) : 0 < feeAt b H := lt_of_lt_of_le (by norm_num) (feeAt_pos b H)
variable {b : Bool}
structure Scene (b : Bool) (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 99 ≤ log N
  limited : log N ≤ 119
  top : c.b = log N
  width : c.h = 1/64
  start : 0.091 * log N ≤ c.Z
  stop : c.Z ≤ 0.10 * log N
  zmin : 9.875 ≤ c.Z
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.126 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
  above : 17 ≤ ξ
  small : b = false → log N ≤ 106 ∧ 296/3000 * log N ≤ c.Z
  high : b = true → 112 ≤ log N ∧ c.Z ≤ 0.092 * log N
namespace Scene
variable (d : Scene b N c ξ)
include d
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ allowance b := by
  have hu : log N / 3 ≤ c.Y := by linarith only [d.floor,d.width]
  cases b
  · exact (ChenTent.Late.Edge99.short_mass_296 G c d.top d.large d.zmin
      (d.small rfl).2 hu).trans (by norm_num [allowance])
  · exact (ChenTent.Late.Edge99.short_mass G c d.top d.large d.zmin
      d.start hu).trans (by norm_num [allowance])
set_option maxHeartbeats 5000000 in
lemma input (G : GRH) {H : ℕ} (hh : log N ≤ H)
    (h7 : b = true → H ≤ 114 → 274/3000 * log N ≤ c.Z) : MidInput c N (P ξ) (scaler b N c) (feeAt b H) := by
  have hL := d.large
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
  · cases b
    · exact S09.scaleLow_pos G c hz N
    · exact S09.scaleLow_pos G c hz N
  · rw [mul_comm]
    cases b
    · simp only [feeAt,priceCode,Bool.false_eq_true,ite_false]
      exact ChenTent.Late.Edge99.edge_price G hL (by linarith only [(d.small rfl).1]) hh c
        d.top hz (j:=29) (by decide) (by
          unfold ChenTent.Medium.edge ChenTent.Medium.num
          norm_num
          linarith only [(d.small rfl).2]) d.floor
    · simp only [feeAt,priceCode,ite_true]
      split
      · rename_i h114
        have hU : (H:ℝ) ≤ 114 := by exact_mod_cast h114
        exact ChenTent.Late.Edge99.edge_price G hL (hh.trans hU) hh c
          d.top hz (j:=7) (by decide) (by
            unfold ChenTent.Medium.edge ChenTent.Medium.num
            norm_num
            linarith only [h7 rfl h114]) d.floor
      exact ChenTent.Late.Edge.edge_price G (by linarith only [(d.high rfl).1])
        (by linarith only [d.limited]) hh c d.top d.start d.floor
  · cases b
    · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
    · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
end Scene
end
section
variable {b : Bool}
section
def ratioCode (b : Bool) : ℕ := if b then 100116 else 100090
lemma m_repr (b : Bool) (H : ℕ) : (priceCode b H:ℝ) = feeAt b H * 100000 := by
  unfold feeAt; ring
lemma ratio_repr (b : Bool) : (ratioCode b:ℝ) = ratioFee b * 100000 := by
  cases b <;> norm_num [ratioFee,ratioCode]
def discount (b : Bool) : ℝ := if b then 0.997583 else 0.99729
lemma discount_nonneg (b : Bool) : 0 ≤ discount b := by cases b <;> norm_num [discount]
lemma gain (d : Scene b N c ξ) : log N - 0.28768 ≤ discount b * c.b := by
  cases b
  · norm_num [discount]
    linarith only [d.top,(d.small rfl).1]
  · norm_num [discount]
    linarith only [d.top,d.limited]
set_option maxHeartbeats 5000000 in
lemma fee_weight {M A : ℝ} (d : Scene b N c ξ) (G : GRH) (hm : 0 ≤ M) (ha : 0 ≤ A) :
    discount b * (scaler b N c * v (P ξ ++ seven) * M * (1+A) / V N c.z) ≤
      ratioFee b*M*c.Z/ξ*(1+A) := by
  have hz : 9.875 ≤ c.Z := d.zmin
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
  · apply (mul_le_mul_of_nonneg_left (S09.scaleLow_ratio G c hz hξ hm ha N)
      (discount_nonneg true)).trans
    norm_num [discount,ratioFee]
    simp only [div_eq_mul_inv] at hp ⊢
    linarith only [hp]
def Adequate (b : Bool) (_N : ℕ) (z : OpeningGroup) : Prop :=
  val z.m ≤ feeAt b z.H ∧ allowance b ≤ val z.W ∧ 99 ≤ z.H
theorem adequate_low (hn : 100000*z.m ≤ priceCode b z.H*S ∧
    (if b then 1301 else 1220)*S ≤ 1000*z.W ∧ 99 ≤ z.H) :
    Adequate b N z := by
  have he : (100000:ℝ)*z.m ≤ priceCode b z.H*S := by exact_mod_cast hn.1
  have hw : ((if b then (1301:ℕ) else 1220):ℝ)*S ≤ 1000*z.W := by exact_mod_cast hn.2.1
  rw [m_repr] at he
  refine ⟨?_,?_,hn.2.2⟩
  · rw [val,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
  · rw [allowance,val,le_div_iff₀ SpectralChen.Lanes.positive]
    cases b <;> norm_num at hw ⊢ <;> linarith only [hw]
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
  refine Central3.Plan.of_grh G G.complete (by linarith only [hL]) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width ?_ ?_ ?_ ?_ ?_ ?_ hm hM.1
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
    (h7 : b = true → z.H ≤ 114 → 274/3000 * log N ≤ c.Z)
    (hy : c.Y = (r.iy:ℝ)/128) (hS : allowance b ≤ val z.W) (hpay : Adequate b N z) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      ratioFee b*(feeAt b z.H)*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 17 ≤ (t:ℝ)/z.K := d.above
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hN : log N ≤ (z.H:ℝ) := hu.trans (show (r.hi:ℝ)/128 ≤ z.H from e.hi)
  have h := d.input G hN h7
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
  have h₁ := h.cut_triple99 hn d.large (discount_nonneg b) (gain d) d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [Central5.result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (fee_weight d G (fee_pos b z.H).le (val_nonneg _))
end
end
section
def limitCost (strong : Bool) : ℕ := if strong then 9932550 else 9999560
def paid (D X A Z K T H : ℕ) (strong : Bool) : Bool :=
  decide (10000000*(2*D*S+X)*(1000*128*T) + 2*ratioCode strong*priceCode strong H*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(1000*128*T))
theorem cost {D X A Z K T H : ℕ} {b : Bool} (_hk : 0 < K) (ht : 0 < T)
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
def claim (b : Bool) (N : ℕ) : Prop :=
  if b then (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
  else 0 < ChenMiddle.count N
set_option maxHeartbeats 5000000 in
theorem lower {b : Bool} (hn : 4 ≤ N) (d : Scene b N c ξ)
    (h : (1-(limitCost b:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*(log N-0.6931)/3)) : claim b N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [d.large]
  have hz : 9.875 ≤ c.Z := d.zmin
  have hv : 0.738 / c.Z ≤ V N c.z := Grid.V_lower ChenTent.lines hz N
  rw [div_le_iff₀ (by linarith only [hz])] at hv
  cases b
  · change 0 < ChenMiddle.count N
    have hp := B_pos hn .first c.z
    by_contra! hh
    have e : ChenMiddle.count N = 0 := by omega
    rw [e, Nat.cast_zero,zero_mul] at h
    norm_num [limitCost] at h
    linarith only [h,hp]
  · change (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
    have hv' : 0.738 ≤ V N c.z * (0.092*log N) :=
      hv.trans (mul_le_mul_of_nonneg_left (d.high rfl).2 (V_pos _ _).le)
    have h₀ := mul_le_mul_of_nonneg_left
      (show log N-0.6931 ≤ 0.99418 * log N by linarith only [d.limited])
      (Nat.cast_nonneg (α:=ℝ) (ChenMiddle.count N))
    have h₁ : (1-(limitCost true:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
        (ChenMiddle.count N:ℝ)*(2*0.99418*log N/3) := by linarith only [h,h₀]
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
  decide (z.K ∣ 32 ∧ 1220*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) &&
  (normal z).valid && z.valid && (certificate5 z) && TFlex.verified z (height z) &&
  TFlex.accept z (height z) (depth z) L && Central5.accept z true (depth z) R
def shape (b : Bool) (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 99*128 ≤ r.lo ∧ r.hi ≤ 119*128 ∧ 91*r.hi ≤ 1000*r.iz ∧ 1000*r.iz ≤ 100*r.lo ∧
      r.hi+6 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 63*r.hi*z.K ≤ 500*128*t ∧ 5*128*t ≤ r.lo*z.K ∧
      17*z.K ≤ t ∧ (b = false → r.hi ≤ 106*128 ∧ 296*r.hi ≤ 3000*r.iz) ∧
      (b = true → 112*128 ≤ r.lo ∧ 1000*r.iz ≤ 92*r.lo) ∧
      (b = true → z.H ≤ 114 → 274*r.hi ≤ 3000*r.iz))
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (TFlex.minus r z (height z)) (TFlex.debit r z (height z)) (tr z (r.k z) t) r.iz z.K t z.H b
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  Central3.chkAux it.1 (normal z) && FiveCell.shape b z it.1 it.2 L R &&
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
  ⟨z.n,OpeningGroup.capInt true,depth z,z.K,Central5.initial z true⟩
def localRead (z : OpeningGroup) (L R : ℕ) (b : Bool) (r : Row) (t : ℕ) (a d : Pair) :=
  Central3.chkAux r (normal z) && FiveCell.shape b z r t L R &&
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
theorem RowsOK.entire (f : RowsOK z L R b xs)
    (hp : (prJob z).Point ((prJob z).len L) x)
    (hq : (refJob z).Point ((refJob z).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 1220*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) = true)
    (hn : (normal z).valid = true) (hv : z.valid = true) (hc : (certificate5 z) = true) (hc' : TFlex.verified z (height z) = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hs,hn⟩,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
end
end SignedReflection.Reciprocal.S09.FiveCell
namespace ChenTent
namespace Late.Core.Chord
namespace Twelve
section
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
section
variable {R u b l t d m s : ℝ}
def q (d m s t : ℝ) := s*((t-d)*(t-d-m))
def Q (d m s t : ℝ) := s*((t-d)^3/3-m*(t-d)^2/2)
def A (d m s l t : ℝ) := Q d m s t - Q d m s l
set_option maxHeartbeats 5000000 in
lemma ends (hθ : Theta u) {v : ℝ} (hy : exp (u-2) ≤ R-v*b) (hv : 0 ≤ v)
    (hb : 0 < b) (hq : 0 ≤ q d m s v ∧ q d m s v ≤ 4) :
    |poly (R-d*b) (m*b) s (R-v*b) * thetaN 1 (R-v*b) -
      poly (R-d*b) (m*b) s (R-v*b) * (R-v*b)| ≤ 0.00004*b^2*R := by
  have he : poly (R-d*b) (m*b) s (R-v*b) = q d m s v * b^2 := by
    unfold poly q
    ring
  have hp : 0 < R := by linarith only [mul_nonneg hv hb.le, (exp_pos _).trans_le hy]
  obtain ⟨hl,hr⟩ := hθ _ hy
  have h : |thetaN 1 (R-v*b) - (R-v*b)| ≤ 0.00001*R :=
    abs_le.mpr (by constructor <;> linarith only [hl,hr,mul_nonneg hv hb.le])
  rw [←mul_sub,he,abs_mul,abs_of_nonneg (mul_nonneg hq.1 (sq_nonneg _))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hq.2 (sq_nonneg _)) h
    (abs_nonneg _) (by positivity)).trans_eq (by ring)
set_option maxHeartbeats 5000000 in
theorem interval_cost (hθ : Theta u) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp u ≤ R)
    (hl : 1 ≤ l) (ht : t ≤ 3) (he : l ≤ t) (hf : t-l ≤ 1)
    (h₁ : 0 ≤ q d m s l ∧ q d m s l ≤ 4) (h₂ : 0 ≤ q d m s t ∧ q d m s t ≤ 4)
    (hs : ∀ a ∈ Set.Icc (R-t*b) (R-l*b), |slope (R-d*b) (m*b) s a| ≤ 3*(2*b)) :
    ∑ p ∈ Ioc ⌊R-t*b⌋₊ ⌊R-l*b⌋₊, poly (R-d*b) (m*b) s p * thetaWeight 1 p ≤
      A d m s l t*b^3 + 0.00014*b^2*R := by
  have h₀ := room hR
  have h₃ : exp (u-2) ≤ R-t*b := by
    linarith only [h₀, hc, mul_le_mul_of_nonneg_right ht hb.le]
  have h₄ : R-t*b ≤ R-l*b := by linarith only [mul_le_mul_of_nonneg_right he hb.le]
  have h₅ : R-l*b ≤ R := by linarith only [mul_le_mul_of_nonneg_right hl hb.le,hb]
  have hL := (abs_le.mp (ends hθ (h₃.trans h₄) (by linarith) hb h₁)).2
  have hT := (abs_le.mp (ends hθ h₃ (by linarith) hb h₂)).1
  apply (poly_price hθ _ _ _ h₃ h₄ h₅ hs).trans
  have hA : area (R-d*b) (m*b) s (2*b) R (R-l*b) -
      area (R-d*b) (m*b) s (2*b) R (R-t*b) =
      A d m s l t*b^3 - poly (R-d*b) (m*b) s (R-l*b) * (R-l*b) +
      poly (R-d*b) (m*b) s (R-t*b) * (R-t*b) + 0.00006*(t-l)*b^2*R := by
    unfold area A Q poly
    ring
  rw [hA]
  linarith only [hL,hT,mul_le_mul_of_nonneg_right hf
    (mul_nonneg (sq_nonneg b) ((exp_pos _).le.trans hR))]
end
section
variable {R u b l t d m s a : ℝ} {S : Finset ℕ}
def legal (d m s l t : ℝ) :=
  (0 ≤ q d m s l ∧ q d m s l ≤ 4) ∧
  (0 ≤ q d m s t ∧ q d m s t ≤ 4) ∧ 0 ≤ A d m s l t
set_option maxHeartbeats 5000000 in
lemma slab_B (hθ : Theta u) (ha : Band a) (hR : exp u ≤ R)
    (hl : 1 ≤ l) (ht : t ≤ 3) (he : l ≤ t) (hf : t-l ≤ 1)
    (hS : Slice a R (R-t*(a*R)) (R-l*(a*R)) S)
    (f : ℝ → ℝ) (hpos : ∀ x, 0 ≤ f x) (hz : ∀ x, H a x = 0 → f x = 0)
    (hv : legal d m s l t)
    (hs : ∀ z ∈ Set.Icc (R-t*(a*R)) (R-l*(a*R)),
      |slope (R-d*(a*R)) (m*(a*R)) s z| ≤ 3*(2*(a*R)))
    (hg : ∀ z : ℝ, R-t*(a*R) ≤ z → z ≤ R-l*(a*R) →
      f (z/R)*(3*(a*R)^2) = poly (R-d*(a*R)) (m*(a*R)) s z) :
    (∑ p ∈ S, f (p/R)*thetaWeight 1 p) ≤ (A d m s l t/2 + 0.00028)/6*R := by
  have hR' := (exp_pos _).trans_le hR
  have hb := mul_pos ha.pos hR'
  have hc : a*R ≤ R/4 := by linarith only [mul_le_mul_of_nonneg_right ha.hi hR'.le]
  have hy : 0 ≤ R-t*(a*R) := by
    linarith only [hc, mul_le_mul_of_nonneg_right ht hb.le,hR']
  have hw : 0 ≤ R-l*(a*R) := by
    linarith only [hy,mul_le_mul_of_nonneg_right he hb.le]
  have H₁ := (sample_interval hy hw hS f hpos hz _ hg).trans
    (interval_cost hθ hb hc hR hl ht he hf hv.1 hv.2.1 hs)
  apply le_of_mul_le_mul_right _ (show 0 < 3*(a*R)^2 by positivity)
  linarith only [H₁,mul_le_mul_of_nonneg_left hc
    (mul_nonneg hv.2.2 (sq_nonneg (a*R)))]
set_option maxHeartbeats 5000000 in
lemma slab_T {U V : ℝ} (hR : 0 < R) (hu : 33 ≤ u)
    (hh : (∑ p ∈ S, H a (p/R)*thetaWeight 1 p) ≤ (U/2 + 0.00028)/6*R)
    (hj : (∑ p ∈ S, J a (p/R)*thetaWeight 1 p) ≤ (V/2 + 0.00028)/6*R) :
    (∑ p ∈ S, test u a R p) ≤ ((U+V/66)/2 + 0.00029)/6*R := by
  have hJ : 0 ≤ ∑ p ∈ S, J a (p/R)*thetaWeight 1 p := by
    exact sum_nonneg fun _ _ => mul_nonneg (J_nonneg _ _) (theta_nonneg _)
  simp_rw [test,add_mul,div_mul_eq_mul_div (J _ _) _ (thetaWeight _ _)]
  rw [sum_add_distrib,←sum_div]
  have he := div_le_div_of_nonneg_left hJ (by norm_num : (0:ℝ) < 66)
    (show 66 ≤ 2*u by linarith)
  linarith only [hh,hj,hR,he]
def c₁ := (808:ℝ)/1098
def c₂ := (4158:ℝ)/2773
def early (t : ℝ) := (A 0 1 1 1 t + A c₁ (1-c₁) 1.098 1 t/66)/2 + 0.00029
def late (t : ℝ) := (A 0 3 (-1) 2 t + A c₂ (3-c₂) (-2.773) 2 t/66)/2 + 0.00029
set_option maxHeartbeats 5000000 in
theorem early_sum (hθ : Theta u) (ha : Band a) (hu : 33 ≤ u) (hR : exp u ≤ R)
    (hl : 1 ≤ t) (ht : t ≤ 2)
    (h₁ : legal 0 1 1 1 t) (h₂ : legal c₁ (1-c₁) 1.098 1 t)
    (hs : ∀ p ∈ S, H a (p/R) ≠ 0 → R-t*(a*R) < p) :
    (∑ p ∈ S, test u a R p) ≤ early t/6*R := by
  have hR' := (exp_pos _).trans_le hR
  have hl' := mul_le_mul_of_nonneg_right ht (mul_pos ha.pos hR').le
  have hS : Slice a R (R-t*(a*R)) (R-1*(a*R)) S := by
    intro p hp hz
    rw [one_mul]
    exact ⟨hs p hp hz,(first_nonzero ha hR' hz).2.le⟩
  unfold early
  apply slab_T hR' hu
  · apply slab_B hθ ha hR le_rfl (by linarith) hl (by linarith) hS _ (fun x => (H_bounds a x).1)
      (fun _ e => e) h₁
    · intro z hz
      unfold slope
      exact abs_le.mpr (by constructor <;> linarith only [hz.1,hz.2,hl',mul_pos ha.pos hR'])
    · intro z hx hy
      rw [zero_mul,sub_zero,one_mul]
      exact H_poly_right ha.pos hR' (by linarith only [hx,hl']) (by linarith only [hy])
  · apply slab_B hθ ha hR le_rfl (by linarith) hl (by linarith) hS _ (J_nonneg a)
      (fun _ e => J_zero e) h₂
    · intro z hz
      unfold slope c₁
      exact abs_le.mpr (by constructor <;> linarith only [hz.1,hz.2,hl',mul_pos ha.pos hR'])
    · intro z hx hy
      rw [sub_mul 1 c₁,one_mul]
      exact J_poly_right ha.pos hR' (by linarith only [hx,hl']) (by linarith only [hy])
set_option maxHeartbeats 5000000 in
theorem late_sum (hθ : Theta u) (ha : Band a) (hu : 33 ≤ u) (hR : exp u ≤ R)
    (hl : 2 ≤ t) (ht : t ≤ 3)
    (h₁ : legal 0 3 (-1) 2 t) (h₂ : legal c₂ (3-c₂) (-2.773) 2 t)
    (hS : Slice a R (R-t*(a*R)) (R-2*(a*R)) S) :
    (∑ p ∈ S, test u a R p) ≤ late t/6*R := by
  have hR' := (exp_pos _).trans_le hR
  have hl' := mul_le_mul_of_nonneg_right ht (mul_pos ha.pos hR').le
  unfold late
  apply slab_T hR' hu
  · apply slab_B hθ ha hR (by norm_num) ht hl (by linarith) hS _ (fun x => (H_bounds a x).1)
      (fun _ e => e) h₁
    · intro z hz
      unfold slope
      exact abs_le.mpr (by constructor <;> linarith only [hz.1,hz.2,hl',mul_pos ha.pos hR'])
    · intro z hx hy
      rw [zero_mul,sub_zero]
      exact H_poly_left ha.pos hR' (by linarith only [hx,hl']) hy
  · apply slab_B hθ ha hR (by norm_num) ht hl (by linarith) hS _ (J_nonneg a)
      (fun _ e => J_zero e) h₂
    · intro z hz
      unfold slope c₂
      exact abs_le.mpr (by constructor <;> linarith only [hz.1,hz.2,hl',mul_pos ha.pos hR'])
    · intro z hx hy
      rw [sub_mul 3 c₂]
      exact J_poly_left ha.pos hR' (by linarith only [hx,hl']) hy
end
section
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
section
variable {u t d V y : ℝ} {N q r : ℕ} {S : Finset ℕ}
def Limit (d V : ℝ) : Prop := ∃ t y : ℝ, 1-t*0.24999 ≤ y ∧ 0 ≤ t ∧
  (∃ n k : ℕ, 0 < n ∧ y^n*2^k ≤ 1 + k*0.693147180 - n*d) ∧
  ((1 ≤ t ∧ t ≤ 2 ∧ legal 0 1 1 1 t ∧ legal c₁ (1-c₁) 1.098 1 t ∧ early t ≤ V) ∨
   (2 ≤ t ∧ t ≤ 3 ∧ legal 0 3 (-1) 2 t ∧ legal c₂ (3-c₂) (-2.773) 2 t ∧
      late t + 0.4207 ≤ V))
def row (u : ℝ) (N q : ℕ) (S : Finset ℕ) (r : ℕ) :=
  ∑ p ∈ S, test u (alpha N) (scale N q r) p
def table (C V : ℝ) (r : ℕ) := C * V * (1/(r:ℝ))
lemma table_scale (_hn : 0 < N) (_hq : q.Prime) (_hr : r.Prime) (V : ℝ) :
    V/6 * scale N q r = table (((N:ℝ)/q)/6) V r := by
  unfold table scale
  ring
set_option maxHeartbeats 5000000 in
theorem limited (hθ : Theta u) (ha : Band (alpha N)) (hu : 33 ≤ u)
    (hn : 0 < N) (hq : q.Prime) (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p)
    (hr : r.Prime) (h : B (log N) q-u-d < log r) (hd : Limit d V) (hv : 0 ≤ V) :
    row u N q S r ≤ table (((N:ℝ)/q)/6) V r := by
  have hR := scale_pos hn hq hr
  have hlow : ∀ s ∈ S, exp u < (s:ℝ) := fun s h =>
    (lt_log_iff_exp_lt (by exact_mod_cast (hs s h).1.pos)).mp (hs s h).2
  obtain ⟨t,y,hy,ht,⟨n,k,hnk,hdk⟩,he⟩ := hd
  have h₀ (p : ℕ) (hp : p ∈ S) (hz : H (alpha N) (p/scale N q r) ≠ 0) :
      scale N q r - t*(alpha N * scale N q r) < p :=
    by_ratio hR (ratio_log hn hq hr (hs p hp).1 h (hs p hp).2)
      (show 1-t*alpha N ≤ y by linarith only [hy,mul_le_mul_of_nonneg_left ha.lo ht])
      hz ha n k hnk hdk
  rw [←table_scale hn hq hr]
  by_cases hu' : exp u ≤ scale N q r
  · rcases he with ⟨hl,hg,hh,hj,hv'⟩|⟨hl,hg,hh,hj,hv'⟩
    · exact (early_sum hθ ha hu hu' hl hg hh hj h₀).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv' (by norm_num)) hR.le)
    let Z := fun p : ℕ => (p:ℝ) ≤ scale N q r-2*(alpha N*scale N q r)
    have hm : Slice (alpha N) (scale N q r) (scale N q r-t*(alpha N*scale N q r))
        (scale N q r-2*(alpha N*scale N q r)) (S.filter Z) :=
      fun p hp hz => ⟨h₀ p (mem_filter.mp hp).1 hz,(mem_filter.mp hp).2⟩
    have hn' : Half (alpha N) (scale N q r) (S.filter (fun p => ¬Z p)) :=
      fun _ h _ => not_le.mp (mem_filter.mp h).2
    rw [row,←sum_filter_add_sum_filter_not S Z]
    apply (add_le_add (late_sum hθ ha hu hu' hl hg hh hj hm)
      (half_sum_sharp_edge hθ ha hu hR hn' (fun p h => hlow p (mem_filter.mp h).1))).trans
    linarith only [mul_le_mul_of_nonneg_right hv' hR.le]
  rw [row,sum_eq_zero (fun p hp => test_zero ha hR ((not_le.mp hu').trans (hlow p hp)).le)]
  positivity
lemma row_zero (ha : Band (alpha N)) (hn : 0 < N) (hq : q.Prime)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p)
    (hr : r.Prime) (h : B (log N) q-u-0.2876 < log r) :
    row u N q S r ≤ table (((N:ℝ)/q)/6) 0 r := by
  have hR := scale_pos hn hq hr
  unfold row table
  rw [no_support ha (fun p hp => ratio_log hn hq hr (hs p hp).1 h (hs p hp).2)]
  simp
end
section
variable {u b k E C d v w D D' : ℝ} {N q r : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
def Sweep (S : Finset ℕ) (f : ℕ → ℝ) (C u b k E v D : ℝ) :=
  (∑ r ∈ S, min (f r) (table C v r)) ≤ C * (v-D*k/u) * (log (b/u)+E)
lemma start (S : Finset ℕ) (f : ℕ → ℝ) (C u b k E : ℝ) :
    Sweep S f C u b k E 0 0 := by
  unfold Sweep table
  simp only [zero_mul,mul_zero,zero_div,sub_zero]
  exact sum_nonpos fun _ _ => min_le_right _ _
structure Costs (S : Finset ℕ) (C u b k E : ℝ) : Prop where
  pos : 0 ≤ C
  hE : 0 ≤ E
  ht2 : T2 u E
  hu : 33 ≤ u
  hb : u ≤ b
  hk : 0 ≤ k
  hku : k ≤ 33
  hc : k*(b/u)*(log (b/u)+E) ≤ 1
  hs : ∀ p ∈ S, Nat.Prime p ∧ u < log p
set_option maxHeartbeats 5000000 in
theorem step (h : Costs S C u b k E) (h₀ : Sweep S f C u b k E v D)
    (hr : ∀ r ∈ S, b-d < log r → f r ≤ table C v r)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hv : v ≤ w) (he : D' ≤ D+d*(w-v)) :
    Sweep S f C u b k E w D' := by
  have hc := cut_variable_edge h.hE h.ht2 h.hu h.hb hd hd' h.hk h.hku h.hc S h.hs
  have hnn := mul_nonneg h.pos (sub_nonneg.mpr hv)
  have h₁ (r : ℕ) (hᵣ : r ∈ S) : min (f r) (table C w r) ≤
      min (f r) (table C v r) +
       (if log r ≤ b-d then C*(w-v)*(1/(r:ℝ)) else 0) := by
    split
    · rw [← min_add_add_right]
      apply le_min
      · exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg hnn (by positivity)))
      · apply (min_le_right _ _).trans_eq
        unfold table
        ring
    · rename_i h'
      rw [add_zero,min_eq_left (hr r hᵣ (not_le.mp h'))]
      exact min_le_left _ _
  have h₂ := mul_le_mul_of_nonneg_left hc hnn
  rw [cut,mul_sum,sum_filter] at h₂
  unfold Sweep at *
  apply (sum_le_sum h₁).trans
  rw [sum_add_distrib]
  apply (add_le_add h₀ h₂).trans
  have hu : 0 < u := by linarith only [h.hu]
  have h₃ := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he h.hk) hu.le)
    (mul_nonneg h.pos (log_posE_edge h.hE h.hu h.hb))
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₃]
theorem finish (h : Sweep S f C u b k E v D)
    (hr : ∀ r ∈ S, f r ≤ table C v r) :
    (∑ r ∈ S, f r) ≤ C * (v-D*k/u) * (log (b/u)+E) := by
  exact (sum_le_sum (fun r hr' => le_min le_rfl (hr r hr'))).trans h
end
end
end
section
lemma limit1 : Limit 0.37503 0.01879 := by
  refine ⟨1.251,0.68726251,by norm_num,by norm_num,⟨24,13,by decide,by norm_num⟩,
    Or.inl ?_⟩
  norm_num [legal,q,A,Q,early,c₁]
lemma limit2 : Limit 0.43693 0.05595 := by
  refine ⟨1.416,0.64601416,by norm_num,by norm_num,⟨27,17,by decide,by norm_num⟩,
    Or.inl ?_⟩
  norm_num [legal,q,A,Q,early,c₁]
lemma limit3 : Limit 0.49426 0.1088 := by
  refine ⟨1.56,0.6100156,by norm_num,by norm_num,⟨7,5,by decide,by norm_num⟩,
    Or.inl ?_⟩
  norm_num [legal,q,A,Q,early,c₁]
lemma limit4 : Limit 0.54944 0.17609 := by
  refine ⟨1.691,0.57726692,by norm_num,by norm_num,⟨29,23,by decide,by norm_num⟩,
    Or.inl ?_⟩
  norm_num [legal,q,A,Q,early,c₁]
lemma limit5 : Limit 0.60373 0.25731 := by
  refine ⟨1.813,0.54676813,by norm_num,by norm_num,⟨31,27,by decide,by norm_num⟩,
    Or.inl ?_⟩
  norm_num [legal,q,A,Q,early,c₁]
lemma limit6 : Limit 0.65774 0.35195 := by
  refine ⟨1.928,0.51801929,by norm_num,by norm_num,⟨39,37,by decide,by norm_num⟩,
    Or.inl ?_⟩
  norm_num [legal,q,A,Q,early,c₁]
lemma limit7 : Limit 0.71279 0.46002 := by
  refine ⟨2.039,0.49027039,by norm_num,by norm_num,⟨35,36,by decide,by norm_num⟩,
    Or.inr ?_⟩
  norm_num [legal,q,A,Q,late,c₂]
lemma limit8 : Limit 0.76836 0.56184 := by
  refine ⟨2.145,0.46377145,by norm_num,by norm_num,⟨37,41,by decide,by norm_num⟩,
    Or.inr ?_⟩
  norm_num [legal,q,A,Q,late,c₂]
lemma limit9 : Limit 0.82548 0.6539 := by
  refine ⟨2.248,0.43802248,by norm_num,by norm_num,⟨21,25,by decide,by norm_num⟩,
    Or.inr ?_⟩
  norm_num [legal,q,A,Q,late,c₂]
lemma limit10 : Limit 0.88425 0.73569 := by
  refine ⟨2.348,0.41302349,by norm_num,by norm_num,⟨29,37,by decide,by norm_num⟩,
    Or.inr ?_⟩
  norm_num [legal,q,A,Q,late,c₂]
lemma limit11 : Limit 0.94475 0.8069 := by
  refine ⟨2.445,0.38877446,by norm_num,by norm_num,⟨11,15,by decide,by norm_num⟩,
    Or.inr ?_⟩
  norm_num [legal,q,A,Q,late,c₂]
lemma limit12 : Limit 1 0.86796 := by
  refine ⟨2.54,0.36502541,by norm_num,by norm_num,⟨11,16,by decide,by norm_num⟩,
    Or.inr ?_⟩
  norm_num [legal,q,A,Q,late,c₂]
end
end Twelve
section
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_pos)
variable {E : ℝ} {N q : ℕ}
def priceAt_twelve (a k : ℝ) := 1.00012+(0.416882-0.723*k)/a
set_option maxHeartbeats 5000000 in
theorem row_cut_twelve (hθ : Theta (A (log N))) (hE : 0 ≤ E)
    (ht2 : T2 (A (log N)) E) (hn : 0 < N) (hL : 99 ≤ log N) (hU : log N ≤ 114)
    (hq : q.Prime) (hlog : log q ≤ log N / 3)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 33)
    (hc : k*((B (log N) q-A (log N))/A (log N))*
      (log ((B (log N) q-A (log N))/A (log N))+E) ≤ 1) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ A (log N) < log p) :
    (∑ r ∈ S, ∑ s ∈ S, test (A (log N)) (alpha N) (scale N q r) s) ≤
      priceAt_twelve (A (log N)) k/6 * ((N:ℝ)/q) * (log ((B (log N) q - A (log N))/A (log N)) + E) := by
  let u := A (log N)
  let b := B (log N) q - u
  have ha := band (large_nat_edge hL)
  have hu : 33 ≤ u := by unfold u A; linarith
  have hu' : u ≤ 38 := by unfold u A; linarith
  have hb : u ≤ b := by unfold b B u A; linarith
  let C := ((N:ℝ)/q)/6
  let f := Twelve.row u N q S
  have c : Twelve.Costs S C u b k E := ⟨by unfold C; positivity,
    hE,ht2,hu,hb,hk,hk',hc,hs⟩
  have h0 := Twelve.start S f C u b k E
  have h1 := Twelve.step c h0 (w:=0.01879) (D':=0.005404) (d:=0.2876)
    (fun r hr hd => Twelve.row_zero ha hn hq hs (hs r hr).1 hd)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := Twelve.step c h1 (w:=0.05595) (D':=0.0193401) (d:=0.37503)
    (fun r hr hd => Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit1 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := Twelve.step c h2 (w:=0.1088) (D':=0.0424318) (d:=0.43693)
    (fun r hr hd => Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit2 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := Twelve.step c h3 (w:=0.17609) (D':=0.0756905) (d:=0.49426)
    (fun r hr hd => Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit3 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := Twelve.step c h4 (w:=0.25731) (D':=0.120316) (d:=0.54944)
    (fun r hr hd => Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit4 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 := Twelve.step c h5 (w:=0.35195) (D':=0.177453) (d:=0.60373)
    (fun r hr hd => Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit5 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 := Twelve.step c h6 (w:=0.46002) (D':=0.2485349) (d:=0.65774)
    (fun r hr hd => Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit6 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 := Twelve.step c h7 (w:=0.56184) (D':=0.3211111) (d:=0.71279)
    (fun r hr hd => Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit7 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 := Twelve.step c h8 (w:=0.6539) (D':=0.3918463) (d:=0.76836)
    (fun r hr hd => Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit8 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 := Twelve.step c h9 (w:=0.73569) (D':=0.4593623) (d:=0.82548)
    (fun r hr hd => Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit9 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 := Twelve.step c h10 (w:=0.8069) (D':=0.5223297) (d:=0.88425)
    (fun r hr hd => Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit10 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 := Twelve.step c h11 (w:=0.86796) (D':=0.5800161) (d:=0.94475)
    (fun r hr hd => Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit11 (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 := Twelve.step c h12 (w:=full u) (D':=0.723) (d:=1)
    (fun r hr hd => Twelve.limited hθ ha hu hn hq hs (hs r hr).1 hd Twelve.limit12 (by norm_num))
    (by norm_num) (by norm_num) (by linarith only [full_lower_edge hu hu'])
    (by linarith only [full_lower_edge hu hu'])
  have hh (r : ℕ) (hr : r ∈ S) : f r ≤ Twelve.table C (full u) r := by
    have hlow : ∀ s ∈ S, exp u < (s:ℝ) := fun s h =>
      (lt_log_iff_exp_lt (by exact_mod_cast (hs s h).1.pos)).mp (hs s h).2
    unfold C f Twelve.row
    rw [←Twelve.table_scale hn hq (hs r hr).1]
    exact test_sum_general hθ ha (by linarith) (scale_pos hn hq (hs r hr).1) S hlow
  apply (Twelve.finish h13 hh).trans_eq
  unfold C b u priceAt_twelve full
  ring
end
end Late.Core.Chord
namespace Cut12
open ChenTent.Medium (num edge start finish)
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s H P : ℕ} {L : ℝ}
section
def est (i : ℕ) := logval 1000 (2000-num i) + up D 5000000
def steps (i : ℕ) := min 33000 (1000000*D / ((2000-num i)*est i))
def coeff (H i : ℕ) := H*1000120 + 416882 - 723*steps i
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
     723*steps i ≤ H*1000120 + 416882 ∧ raw H (i+1) ≤ raw H i)) &&
    decide (((List.range 733).map (cost H)).sum + raw H 0 * up D 500 ≤ P*H*D^2)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert34 : fits 34 544915 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert35 : fits 35 545418 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert36 : fits 36 545893 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert37 : fits 37 546342 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert38 : fits 38 546767 = true := by decide +kernel
def t (H : ℕ) :=
  if H ≤ 102 then 34 else if H ≤ 105 then 35 else if H ≤ 108 then 36 else
    if H ≤ 111 then 37 else 38
def fullPrice (H : ℕ) :=
  if H ≤ 102 then 544915 else if H ≤ 105 then 545418 else if H ≤ 108 then 545893 else
    if H ≤ 111 then 546342 else 546767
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
    723*steps i ≤ H*1000120 + 416882 ∧ raw H (i+1) ≤ raw H i := by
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
open ChenTent.Late.Core.Chord (priceAt_twelve)
def saving (i : ℕ) := (steps i:ℝ)/1000
set_option maxHeartbeats 5000000 in
lemma fee (hf : fits H P = true) (hi : i < 733) {u : ℝ}
    (hu : 33 ≤ u) (hmax : u ≤ H) :
    0 ≤ saving i ∧ saving i ≤ 33 ∧ priceAt_twelve u (saving i) ≤ (coeff H i:ℝ)/(H*1000000) := by
  obtain ⟨h₁,h₂,_,h₃,_⟩ := valid hf hi
  have ht : (1000:ℝ) ≤ steps i := by exact_mod_cast h₁
  have ht' : (steps i:ℝ) ≤ 33000 := by exact_mod_cast h₂
  have h : 0 < (H:ℝ) := by linarith
  have h' : 0 < u := by linarith
  unfold saving priceAt_twelve
  refine ⟨by positivity, by linarith, ?_⟩
  rw [coeff, Nat.cast_sub h₃]
  push_cast
  apply le_trans (b:=1.00012 + (0.416882 - 0.723*((steps i:ℝ)/1000))/H)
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
    priceAt_twelve (L/3) (saving i) * unit L q ≤ rate H i * (1/(q:ℝ)) := by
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
end Cut12
namespace Late.Edge12
open ChenTent.Cut12 (unit)
open ChenTent.Late.Core (A)
open ChenTent.Late.Core.Chord (row_cut_twelve priceAt_twelve)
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
      (N:ℝ)/12 * (priceAt_twelve (A (log N)) k * unit (log N) q) := by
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
  have hrow := row_cut_twelve (E:=1/5000000) (Edge99.theta_uniform g (by linarith only [hu]))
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
end Late.Edge12
namespace Cut12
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
end Cut12
namespace Late.Edge12
open ChenTent.Cut12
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
  have ht : 544915 ≤ fullPrice H := by unfold fullPrice; split_ifs <;> decide
  have ht' : 544915 ≤ (fullPrice H:ℝ) := by exact_mod_cast ht
  have hr' : (rebate H j:ℝ) ≤ 80000 := by exact_mod_cast hreb
  linarith only [fee_bound H j,ht',hr']
theorem short_mass_299 (g : GRH) (d : Cell) (hb : d.b = log N) (hL : 99 ≤ log N)
    (hz₀ : 9.875 ≤ d.Z) (hz : (299/3000)*log N ≤ d.Z) (hy : log N/3 ≤ d.Y) :
    Fourier.mass (d.short N) ≤ 1.210 := by
  apply Edge99.short_mass_at g d hb hL hz₀ hz hy (by norm_num) (by norm_num)
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.210-0.002) 10)
  norm_num [Finset.sum_range_succ,Nat.factorial]
end
end Late.Edge12
end ChenTent
namespace SignedReflection.Reciprocal.S09
namespace TwelveCell
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def ratioFee (b : Bool) : ℝ := if b then 1.00116 else 1.00090
def scaler (b : Bool) (N : ℕ) (c : Cell) := if b then scaleLow N c else scaleLow N c
def normal (z : OpeningGroup) : OpeningGroup := { z with G := z.G-824, b := 6*z.b }
def priceCode (b : Bool) (H : ℕ) :=
  if b then ChenTent.Late.Edge12.priceCode H 10 else ChenTent.Late.Edge12.priceCode H 32
def feeAt (b : Bool) (H : ℕ) : ℝ := priceCode b H / 100000
def allowance (b : Bool) : ℝ := (if b then (1301:ℕ) else 1210)/ (1000:ℝ)
lemma feeAt_pos (b : Bool) (H : ℕ) : 0.20 ≤ feeAt b H := by
  cases b
  · simp only [feeAt,priceCode,Bool.false_eq_true,ite_false]
    exact ChenTent.Late.Edge12.feeAt_pos H (j:=32) (by decide)
  · simp only [feeAt,priceCode,ite_true]
    exact ChenTent.Late.Edge12.feeAt_pos H (j:=10) (by decide)
lemma fee_pos (b : Bool) (H : ℕ) : 0 < feeAt b H := lt_of_lt_of_le (by norm_num) (feeAt_pos b H)
variable {b : Bool}
structure Scene (b : Bool) (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 99 ≤ log N
  limited : log N ≤ 112
  top : c.b = log N
  width : c.h = 1/64
  start : 0.091 * log N ≤ c.Z
  stop : c.Z ≤ 0.10 * log N
  zmin : 9.875 ≤ c.Z
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.126 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
  above : 17 ≤ ξ
  small : b = false → log N ≤ 106 ∧ 299/3000 * log N ≤ c.Z
  high : b = true → 109 ≤ log N ∧ c.Z ≤ 0.093 * log N
namespace Scene
variable (d : Scene b N c ξ)
include d
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ allowance b := by
  have hu : log N / 3 ≤ c.Y := by linarith only [d.floor,d.width]
  cases b
  · exact (ChenTent.Late.Edge12.short_mass_299 G c d.top d.large d.zmin
      (d.small rfl).2 hu).trans (by norm_num [allowance])
  · exact (ChenTent.Late.Edge99.short_mass G c d.top d.large d.zmin
      d.start hu).trans (by norm_num [allowance])
set_option maxHeartbeats 5000000 in
lemma input (G : GRH) {H : ℕ} (hh : log N ≤ H)
    (h7 : b = true → 277/3000 * log N ≤ c.Z) : MidInput c N (P ξ) (scaler b N c) (feeAt b H) := by
  have hL := d.large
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
  · cases b
    · exact S09.scaleLow_pos G c hz N
    · exact S09.scaleLow_pos G c hz N
  · rw [mul_comm]
    cases b
    · simp only [feeAt,priceCode,Bool.false_eq_true,ite_false]
      exact ChenTent.Late.Edge12.edge_price G hL (by linarith only [(d.small rfl).1]) hh c
        d.top hz (j:=32) (by decide) (by
          unfold ChenTent.Medium.edge ChenTent.Medium.num
          norm_num
          linarith only [(d.small rfl).2]) d.floor
    · simp only [feeAt,priceCode,ite_true]
      exact ChenTent.Late.Edge12.edge_price G hL (by linarith only [d.limited]) hh c
        d.top hz (j:=10) (by decide) (by
          unfold ChenTent.Medium.edge ChenTent.Medium.num
          norm_num
          linarith only [h7 rfl]) d.floor
  · cases b
    · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
    · exact reflected_survivalLow d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
end Scene
end
section
variable {b : Bool}
section
def ratioCode (b : Bool) : ℕ := if b then 100116 else 100090
lemma m_repr (b : Bool) (H : ℕ) : (priceCode b H:ℝ) = feeAt b H * 100000 := by
  unfold feeAt; ring
lemma ratio_repr (b : Bool) : (ratioCode b:ℝ) = ratioFee b * 100000 := by
  cases b <;> norm_num [ratioFee,ratioCode]
def discount (b : Bool) : ℝ := if b then 0.997583 else 0.99729
lemma discount_nonneg (b : Bool) : 0 ≤ discount b := by cases b <;> norm_num [discount]
lemma gain (d : Scene b N c ξ) : log N - 0.28768 ≤ discount b * c.b := by
  cases b
  · norm_num [discount]
    linarith only [d.top,(d.small rfl).1]
  · norm_num [discount]
    linarith only [d.top,d.limited]
set_option maxHeartbeats 5000000 in
lemma fee_weight {M A : ℝ} (d : Scene b N c ξ) (G : GRH) (hm : 0 ≤ M) (ha : 0 ≤ A) :
    discount b * (scaler b N c * v (P ξ ++ seven) * M * (1+A) / V N c.z) ≤
      ratioFee b*M*c.Z/ξ*(1+A) := by
  have hz : 9.875 ≤ c.Z := d.zmin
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
  · apply (mul_le_mul_of_nonneg_left (S09.scaleLow_ratio G c hz hξ hm ha N)
      (discount_nonneg true)).trans
    norm_num [discount,ratioFee]
    simp only [div_eq_mul_inv] at hp ⊢
    linarith only [hp]
def Adequate (b : Bool) (_N : ℕ) (z : OpeningGroup) : Prop :=
  val z.m ≤ feeAt b z.H ∧ allowance b ≤ val z.W ∧ 99 ≤ z.H
theorem adequate_low (hn : 100000*z.m ≤ priceCode b z.H*S ∧
    (if b then 1301 else 1210)*S ≤ 1000*z.W ∧ 99 ≤ z.H) :
    Adequate b N z := by
  have he : (100000:ℝ)*z.m ≤ priceCode b z.H*S := by exact_mod_cast hn.1
  have hw : ((if b then (1301:ℕ) else 1210):ℝ)*S ≤ 1000*z.W := by exact_mod_cast hn.2.1
  rw [m_repr] at he
  refine ⟨?_,?_,hn.2.2⟩
  · rw [val,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
  · rw [allowance,val,le_div_iff₀ SpectralChen.Lanes.positive]
    cases b <;> norm_num at hw ⊢ <;> linarith only [hw]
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
  refine Central3.Plan.of_grh G G.complete (by linarith only [hL]) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width ?_ ?_ ?_ ?_ ?_ ?_ hm hM.1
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
    (h7 : b = true → 277/3000 * log N ≤ c.Z)
    (hy : c.Y = (r.iy:ℝ)/128) (hS : allowance b ≤ val z.W) (hpay : Adequate b N z) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      ratioFee b*(feeAt b z.H)*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 17 ≤ (t:ℝ)/z.K := d.above
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hN : log N ≤ (z.H:ℝ) := hu.trans (show (r.hi:ℝ)/128 ≤ z.H from e.hi)
  have h := d.input G hN h7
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
  have h₁ := h.cut_triple99 hn d.large (discount_nonneg b) (gain d) d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [Central5.result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (fee_weight d G (fee_pos b z.H).le (val_nonneg _))
end
end
section
def limitCost (strong : Bool) : ℕ := if strong then 9931800 else 9999560
def paid (D X A Z K T H : ℕ) (strong : Bool) : Bool :=
  decide (10000000*(2*D*S+X)*(1000*128*T) + 2*ratioCode strong*priceCode strong H*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(1000*128*T))
theorem cost {D X A Z K T H : ℕ} {b : Bool} (_hk : 0 < K) (ht : 0 < T)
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
def claim (b : Bool) (N : ℕ) : Prop :=
  if b then (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
  else 0 < ChenMiddle.count N
set_option maxHeartbeats 5000000 in
theorem lower {b : Bool} (hn : 4 ≤ N) (d : Scene b N c ξ)
    (h : (1-(limitCost b:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*(log N-0.6931)/3)) : claim b N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [d.large]
  have hz : 9.875 ≤ c.Z := d.zmin
  have hv : 0.738 / c.Z ≤ V N c.z := Grid.V_lower ChenTent.lines hz N
  rw [div_le_iff₀ (by linarith only [hz])] at hv
  cases b
  · change 0 < ChenMiddle.count N
    have hp := B_pos hn .first c.z
    by_contra! hh
    have e : ChenMiddle.count N = 0 := by omega
    rw [e, Nat.cast_zero,zero_mul] at h
    norm_num [limitCost] at h
    linarith only [h,hp]
  · change (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
    have hv' : 0.738 ≤ V N c.z * (0.093*log N) :=
      hv.trans (mul_le_mul_of_nonneg_left (d.high rfl).2 (V_pos _ _).le)
    have h₀ := mul_le_mul_of_nonneg_left
      (show log N-0.6931 ≤ 0.99418 * log N by linarith only [d.limited])
      (Nat.cast_nonneg (α:=ℝ) (ChenMiddle.count N))
    have h₁ : (1-(limitCost true:ℝ)/10000000 - 0.000043)*B .first N c.z ≤
        (ChenMiddle.count N:ℝ)*(2*0.99418*log N/3) := by linarith only [h,h₀]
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
  decide (z.K ∣ 32 ∧ 1210*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) &&
  (normal z).valid && z.valid && (certificate5 z) && TFlex.verified z (height z) &&
  TFlex.accept z (height z) (depth z) L && Central5.accept z true (depth z) R
def shape (b : Bool) (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 99*128 ≤ r.lo ∧ r.hi ≤ 112*128 ∧ 91*r.hi ≤ 1000*r.iz ∧ 1000*r.iz ≤ 100*r.lo ∧
      r.hi+6 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 63*r.hi*z.K ≤ 500*128*t ∧ 5*128*t ≤ r.lo*z.K ∧
      17*z.K ≤ t ∧ (b = false → r.hi ≤ 106*128 ∧ 299*r.hi ≤ 3000*r.iz) ∧
      (b = true → 109*128 ≤ r.lo ∧ 1000*r.iz ≤ 93*r.lo) ∧
      (b = true → 277*r.hi ≤ 3000*r.iz))
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (TFlex.minus r z (height z)) (TFlex.debit r z (height z)) (tr z (r.k z) t) r.iz z.K t z.H b
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  Central3.chkAux it.1 (normal z) && TwelveCell.shape b z it.1 it.2 L R &&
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
  ⟨z.n,OpeningGroup.capInt true,depth z,z.K,Central5.initial z true⟩
def localRead (z : OpeningGroup) (L R : ℕ) (b : Bool) (r : Row) (t : ℕ) (a d : Pair) :=
  Central3.chkAux r (normal z) && TwelveCell.shape b z r t L R &&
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
theorem RowsOK.entire (f : RowsOK z L R b xs)
    (hp : (prJob z).Point ((prJob z).len L) x)
    (hq : (refJob z).Point ((refJob z).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 1210*S ≤ 1000*z.W ∧ z.d = 256 ∧ 0 < z.H) = true)
    (hn : (normal z).valid = true) (hv : z.valid = true) (hc : (certificate5 z) = true) (hc' : TFlex.verified z (height z) = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨hs,hn⟩,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
end
end TwelveCell
namespace Finer
namespace FinerExtend146
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨146,150,32,2401,1517713074423855,5859183115209017,6991,256,5136868199044128,7487389525⟩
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
def p284:CPX p:=by
 have h:=prep p256 28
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
def q537:CPX q:=by
 have h:=prep q512 25
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 22 18688 0x1a42b202282b102a82af02242ae02a42ac01a42ab01a82aa02242a901a82a801a42a701a82a601a42a501a42a401a42a301a42a201282a100a42a101a42a0012829f00a429f012429e00a829e
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 437 690 true block0 :=
  restart p256.ok q512.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 437 690 true table = true :=
  b0.entire p284.ok q537.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end FinerExtend146
namespace FinerExtend144
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨144,145,32,2321,1517713074423855,5859183115209017,6906,256,5136868199044128,8839548792⟩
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
def p270:CPX p:=by
 have h:=prep p256 14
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
def q512:CPX q:=by
 have h:=prep q480 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 8 18432 0x1a4298012429700a4297012429600a4296012429500a42950124294
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 423 665 true block0 :=
  restart p256.ok q480.ok (by decide +kernel)
def block1:=openRows 1 18544 0x128a99
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 423 665 true block1 :=
  restart p256.ok q512.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 423 665 true table = true :=
  (b0.join b1).entire p270.ok q512.ok
    (by decide +kernel) hn hv hc hc' (by decide +kernel)
end FinerExtend144
end Finer
end SignedReflection.Reciprocal.S09
end
