import Conjectures.Goldbach.ZwsAllSpectral.High102P06

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
section
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset
variable {c : Cell} {N d : ℕ} {H S G m y M t ratio : ℝ}
open SpectralChen.Intervals SmoothingLimit
set_option maxHeartbeats 5000000 in
theorem Rate.low_control (hr : Rate c H ratio) (hL : 150 ≤ log N) (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : N.Coprime d)
    (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ H/2) :
    |c.tL N (Cell.residue N d) - c.tL N (Cell.reference d)| / ((N:ℝ)/6) ≤
      adjustKernel ratio c N H S d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  obtain ⟨J,B₁,C,hj,hb₁,ht,hLJ,hC,hprice⟩ := hr.cap d hd'
  have hm := c.tT8_T9_two (ChenTent.Late.band (ChenTent.Late.Core.large_nat hL)) hn hz hD hY hd hc hj hb₁ ht hLJ hC
  have hcost : c.cost N d ≤ √S + √(2*exp (c.b-2*c.Y)/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right (c.spacing_finite N)
      (by positivity : (0:ℝ) ≤ d))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * √S * √(2*exp (c.b-2*c.Y)/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans (3*c.b/(2*√(N:ℝ))) * (2*Moment.price C J) * c.cost N d
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₂ : 0 ≤ 2 * Moment.price C J := by
    have : 0 ≤ C := le_trans (by positivity) hLJ
    unfold Moment.price
    positivity
  have h₃ := moment_nonneg hH'.le
  have h₄ := hr.pos
  refine le_trans (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) hprice h₂ (by positivity))
    hcost h₁ (by positivity)) ?_
  exact le_of_eq (by unfold adjustKernel kernel; ring)
end
section
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {ξ t H S G m M w C key ratio m₀ : ℝ}
namespace MidInput
variable (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G m₀ M)
include h r
set_option maxHeartbeats 5000000 in
theorem core_product_cost (hL : 150 ≤ log N) (haR : Rate c H ratio) (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ t) :
    ProductBound N (tReflection c N - tReflectedRef c N P) (A ++ I) (adjustKernel ratio c N H S) := by
  have hs : (A ++ I).Sublist (P ++ seven) := by rw [he]; exact ha.append (List.Sublist.refl I)
  have hp : ∀ p ∈ A ++ I, Nat.Prime p := fun p hm => (h.primes p (hs.subset hm)).1
  intro L hd hl ha'
  have hsub := List.Subset.trans hl hs.subset
  have hpr := fun p hm => hp p (hl hm)
  have hprod : L.prod ∣ (A ++ I).prod := by
    obtain ⟨K,hk,hj⟩ := List.subperm_iff.mp (List.subperm_of_subset hd hl)
    rw [← hk.prod_eq]
    exact hj.prod_dvd_prod
  have hb : log L.prod ≤ H/2 := by
    have hle := Nat.le_of_dvd (list_primes_pos hp) hprod
    have hlp := list_primes_pos hpr
    have h₁ := list_primes_pos (J:=A) fun p hm => hp p (by simp [hm])
    have h₂ := list_primes_pos (J:=I) fun p hm => hp p (by simp [hm])
    have hl' := log_le_log (Nat.cast_pos.mpr hlp) (Nat.cast_le.mpr hle)
    rw [List.prod_append,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hl'
    linarith only [hl',ht,r.time,r.height,r.within]
  have hdiv : L.prod ∣ Cell.P (exp ξ) := by
    have e : L.prod = ∏ p ∈ L.toFinset, p := by
      clear * - hd
      induction L with
      | nil => simp
      | cons p L ih =>
        obtain ⟨h,hn⟩ := List.nodup_cons.mp hd
        rw [List.prod_cons,List.toFinset_cons,prod_insert (by simpa using h),ih hn]
    rw [e]
    apply prod_dvd_prod_of_subset _ _ (fun t : ℕ => t)
    intro p hp'
    have hm := hsub (List.mem_toFinset.mp hp')
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor (r.range p hm))),
      h.primes p hm⟩
  have hc : N.Coprime L.prod := list_coprime fun p hm =>
    ((hpr p hm).coprime_iff_not_dvd.mpr (ha' p hm)).symm
  rw [tReflected_trace h.nodup hd hsub hpr ha',abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/6)]
  exact haR.low_control hL h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc r.short r.height hb
set_option maxHeartbeats 5000000 in
theorem core_update (hL : 150 ≤ log N) (haR : Rate c H ratio) (hm : 0 < m) (hM : ratio*m ≤ M) {U : Bounds} (he : P ++ seven = J ++ I)
    (hc : Covers (tReflectedSample c N P key C) (M/0.2814) t w J I U) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t w J I (reprice w H S G m I U) := by
  let V : Bounds := fun k =>
    let x := 2^I.length / v I * debit H S G m (k*w)
    (x,x)
  have hH := c.bpos.le.trans r.height
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hp : ∀ (d : ℕ), 0 < d → ∀ k : ℕ, log I.prod ≤ k*w → k*w ≤ t - log d →
      1.00001 * 2 ^ I.length / v I * (d * adjustKernel ratio c N H S d / M) ≤
        Min.min (V k).1 (V k).2 := by
    intro d hd k _ hk
    simp only [V,min_self]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (adjust_payment (S:=S) haR.pos h.positive hd hH r.time hm hM r.gap hk)
      (by positivity : 0 ≤ 2^I.length / v I))
    exact le_of_eq (by ring)
  have hh := h.price (B:=V) (key:=key) r.length (fun _ => h.core_product_cost r hL haR he)
    (adjust_kernel_cost haR.pos.le _ _ _ hH) he hp
  intro A ha ha' k hk
  have hu := hc A ha ha' k hk
  unfold reprice
  split
  · rename_i hle
    have hx := hh A ha k hle hk
    exact ⟨le_min hu.1 hx.1,le_min hu.2 hx.2⟩
  · exact hu
end MidInput
variable {U : Bounds}
set_option maxHeartbeats 5000000 in
theorem core_reflected_head {c : Cell} {N : ℕ} {P : List ℕ} {ξ S G m M C key : ℝ}
    (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G m₀ M)
    (hL : 150 ≤ log N) (haR : Rate c H ratio) (hm : 0 < m) (hM : ratio*m ≤ M)
    (he : P ++ seven = J ++ I)
    (hh : Head 1.007 w H (13*H) (productPrice w H S G m) I U) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t w J I U := by
  have hcap := h.finite_product_cap (key:=key)
  exact hh.covers hcap.coeff (r.time.trans (by linarith only [r.within,r.height]))
    he hcap.odd hcap.cap_bound (h.product_seed r.height) (fun he hc => h.core_update r hL haR hm hM he hc)
end
end SpectralChen.Resolvent.Finite
namespace SignedReflection.Reciprocal.S09.Core
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
structure Scene (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 150 ≤ log N
  limited : log N ≤ 190
  top : c.b = log N
  width : c.h = 1/64
  start : 0.089 * log N ≤ c.Z
  stop : c.Z ≤ 0.09 * log N
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.12 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
namespace Scene
variable (d : Scene N c ξ)
include d
set_option maxHeartbeats 5000000 in
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ 1.4 := by
  have hL := d.large
  have ha : 13 ≤ 0.089*log N := by linarith
  have hb : 0.089*log N ≤ log N/3 := by linarith
  have h₁ := S09.t2_13 G ha hb
    (c.short N) (by
      intro p hp
      obtain ⟨hpr,hz,hu⟩ := ChenTent.Late.Core.short_interval c d.top d.start
        (by linarith [d.floor,d.width]) hp
      have hp₀ : (0:ℝ) < p := by exact_mod_cast hpr.pos
      exact ⟨hpr,((lt_log_iff_exp_lt hp₀).mp hz).le,(log_le_iff_le_exp hp₀).mp hu⟩)
  have h₂ : log (log N/3 / (0.089*log N)) ≤ log ((2:ℝ)^2) := by
    apply log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [log_pow] at h₂
  norm_num only [Nat.cast_ofNat] at h₂
  unfold Fourier.mass
  linarith only [h₁,h₂,Real.log_two_lt_d9]
set_option maxHeartbeats 5000000 in
lemma input (G : GRH) : MidInput c N (P ξ) (S09.scale13 N c) 0.2836 := by
  have hL := d.large
  have hn : 0 < N := by have := ChenTent.Late.Core.large_nat hL; omega
  have hz : 9.875 ≤ c.Z := by linarith [d.start]
  have hz₁ : 13 ≤ c.Z := by linarith [d.start]
  have hcut : 2 ≤ c.z := cut_big hz
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have hm : c.Z ≤ ξ := by linarith [d.early,d.stop]
  have hw : ξ ≤ c.Y-c.h := by linarith [d.floor,d.late]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => Grid.mem_P_seven hξ
  refine ⟨hn,by linarith,by linarith [d.top],by norm_num,hcut,hm.trans hw,
    by linarith [d.top,d.floor,d.width],P_seven_nodup ξ,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,?_,S09.scale13_pos G c hz₁ N,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Grid.v_lower G hξ) (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [d.late,hL]
  · rw [mul_comm]
    exact ChenTent.Late.Core.cell_main G hL d.limited c d.top d.start d.floor
  · exact reflected_survival13 d.top.ge hz₁ (by linarith [d.top,d.width,d.floor,d.start])
      hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
      (fun _ => Grid.mem_P_seven hz)
end Scene
end SignedReflection.Reciprocal.S09.Core
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset
variable {c : Cell} {N d : ℕ} {H S G m y M t ratio : ℝ}
open SpectralChen.Intervals SmoothingLimit
theorem Rate.tight (hH : 180 ≤ H) (h : ∀ d : ℕ, c.T5 d 0.25 1.77) :
    Rate c H 0.6 := by
  refine ⟨by norm_num,fun d hd => ⟨0.25,1.77,1.77+0.25*(H/2),by norm_num,by norm_num,h d,
    by linarith only [hH],by linarith only [hd],?_⟩⟩
  unfold moment Moment.price
  nlinarith only [sq_nonneg (H-180), hH]
end SpectralChen.Resolvent.Finite
namespace SignedReflection.Reciprocal.S09.Near
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
theorem adequate_tight (hn : 6000*z.m ≤ 2845*S) : Adequate N z := by
  intro c ξ d h
  have hl := d.large
  have hs := d.top
  refine ⟨0.6,Rate.tight (by linarith only [h,hs,hl]) ?_,?_⟩
  · refine c.tight_T5_strong ChenTent.lines.complete d.width ?_ ?_ ?_
    · unfold Cell.lo; linarith [d.floor]
    · unfold Cell.U; linarith [d.ceil,d.stop]
    · unfold Cell.hi Cell.U Cell.lo; linarith [d.floor,d.width,d.start]
  · have he : (6000:ℝ)*z.m ≤ 2845*S := by exact_mod_cast hn
    rw [val,←mul_div_assoc,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
end SignedReflection.Reciprocal.S09.Near
section
open SignedReflection.Reciprocal.S09.Near (tr)
section
noncomputable section
namespace SignedReflection.Reciprocal.S09.Core
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
def Adequate (N : ℕ) (z : OpeningGroup) : Prop :=
  ∀ {c : Cell} {ξ : ℝ}, Scene N c ξ → c.b ≤ z.H →
    ∃ u : ℝ, Rate c z.H u ∧ u*val z.m ≤ 0.2836
theorem adequate_tight (hL : 180 ≤ log N) (hn : 6000*z.m ≤ 2836*S) : Adequate N z := by
  intro c ξ d h
  have hl := hL
  have hs := d.top
  refine ⟨0.6,Rate.tight (by linarith only [h,hs,hl]) ?_,?_⟩
  · refine c.tight_T5_strong ChenTent.lines.complete d.width ?_ ?_ ?_
    · unfold Cell.lo; linarith [d.floor]
    · unfold Cell.U; linarith [d.ceil,d.stop]
    · unfold Cell.hi Cell.U Cell.lo; linarith [d.floor,d.width,d.start]
  · have he : (6000:ℝ)*z.m ≤ 2836*S := by exact_mod_cast hn
    rw [val,←mul_div_assoc,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
namespace Scene
variable (d : Scene N c ξ)
include d
set_option maxHeartbeats 5000000 in
lemma foundation (G : GRH) (e : Entry r z) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.4 ≤ val z.W) :
    PriceInput c N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) 0.1 0.2836 := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  apply PriceInput.of_grh G.complete (by linarith) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width _ _ _ _ (by norm_num) (by norm_num)
  · unfold Cell.lo; linarith [d.floor]
  · unfold Cell.U; linarith [d.top,d.ceil,d.stop]
  · unfold Cell.hi Cell.U Cell.lo; linarith [d.top,d.width,d.floor,d.start]
  · change (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256-c.b+2*c.Y
    linarith only [e.gap,d.top,hu,hy]
end Scene
set_option maxHeartbeats 5000000 in
theorem adjusted {R : ℕ} (G : GRH) (e : Entry r z)
    (hv : z.valid = true) (hi : z.certificate = true) (hd : z.K ∣ 32)
    (ha : accept z true (depth z) R = true)
    (hle : t ≤ R) (hp : pays (Grid.extra z.K t) = true) (hk : r.k z < z.n)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (d : Scene N c ((t:ℝ)/z.K))
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.4 ≤ val z.W) (hpay : Adequate N z) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      1.0018*0.2836*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 17 ≤ (t:ℝ)/z.K := by linarith only [d.large,d.early]
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hz : 13 ≤ c.Z := by linarith only [d.large,d.start]
  have h := d.input G
  have p := d.foundation G e hl hu hy hS
  obtain ⟨u,hr,hM⟩ := hpay d p.height
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (S09.scale13 N c)) (0.2836/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (z.initial true)) :=
    core_reflected_head h p d.large hr e.hm hM (SpectralChen.Lanes.split hx)
      (z.reflected_receipt hv (OpeningGroup.tables hi) (OpeningGroup.head_ok hi true).1)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [e.hi,hu,hl]
  have htrans := SpectralChen.Lanes.transfer (ref := true) G hv hi hd hx (r:=t) rfl ht
    ha hle hp (by norm_num : (0:ℝ) < 0.2836/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.core_triple_bound hn d.large d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (S09.scale13_ratio G c hz hξ (by norm_num) (val_nonneg _) N)
end SignedReflection.Reciprocal.S09.Core
end
end
end
namespace SignedReflection.Reciprocal.S09.Core
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def limitCost (strong : Bool) : ℕ := if strong then 9933200 else 9998000
def paid (D X A Z K T : ℕ) (strong : Bool) : Bool :=
  decide (10000000*(2*D*S+X)*(10*128*T) + 2*10018*2836*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(10*128*T))
theorem cost {D X A Z K T : ℕ} {b : Bool} (_hk : 0 < K) (ht : 0 < T)
    (hb : paid D X A Z K T b = true) :
    val D + units X / 2 +
      1.0018*0.2836*((Z:ℝ)/128)/((T:ℝ)/K)*(1+val A) ≤
      (limitCost b:ℝ)/10000000 := by
  rw [paid, decide_eq_true_eq] at hb
  have hc : (10000000:ℝ)*(2*D*S+X)*(10*128*T) + 2*10018*2836*S*Z*K*((S:ℝ)+A)
      ≤ 2*(limitCost b:ℝ)*(S:ℝ)^2*(10*128*T) := by exact_mod_cast hb
  have hs := SpectralChen.Lanes.positive
  unfold units val
  field_simp
  linarith only [hc]
open SignedReflection.Packets.HalfLine.TFinite
def claim (b : Bool) (N : ℕ) : Prop :=
  if b then (N:ℝ)/(74*(log N)^2) < (ChenMiddle.count N:ℝ)
  else 0 < ChenMiddle.count N
set_option maxHeartbeats 5000000 in
theorem lower {b : Bool} (hn : 4 ≤ N) (d : Scene N c ξ)
    (h : (1-(limitCost b:ℝ)/10000000 - 0.00004)*B .first N c.z ≤
      (ChenMiddle.count N:ℝ)*(2*log N/3)) : claim b N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log N := by linarith only [d.large]
  have hz : 9.875 ≤ c.Z := by linarith only [d.start,d.large]
  have hv : 0.738 / c.Z ≤ V N c.z := Grid.V_lower ChenTent.lines hz N
  rw [div_le_iff₀ (by linarith only [hz])] at hv
  have hv' : 0.738 ≤ V N c.z * (0.09*log N) :=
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
    rw [Rows.B] at h
    norm_num [limitCost] at h
    apply (div_lt_iff₀ (by positivity : 0 < 74*(log N)^2)).mpr
    linarith only [mul_le_mul_of_nonneg_left hv' hn'.le,
      mul_le_mul_of_nonneg_right h hl.le,hn']
end
section
open SignedReflection.Packets.HalfLine
open TFinite (tS tDebit tNet_to_count)
open Near (Item tr reaches reaches_spec)
section
def height (z : OpeningGroup) : ℕ := (193*z.H+263)/80
def zP (z : OpeningGroup) := TSharp.zP z (height z)
lemma height_upper (h : 0 < z.H) : height z ≤ 6*z.H := by
  unfold height; omega
lemma height_lower (z : OpeningGroup) : 2.4125 * (z.H:ℝ) + 2.3 ≤ height z := by
  have he : 193*z.H+184 ≤ 80*height z := by unfold height;omega
  have hh : 193*(z.H:ℝ)+184 ≤ 80*height z := by exact_mod_cast he
  linarith only [hh]
def accepts (z : OpeningGroup) (L R : ℕ) :=
  decide (z.K ∣ 32 ∧ 14*S ≤ 10*z.W ∧ 0 < z.H) &&
  z.valid && z.certificate && (zP z).verified false &&
  accept (zP z) false (depth z) L && accept z true (depth z) R
def shape (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 150*128 ≤ r.lo ∧ r.hi ≤ 190*128 ∧ 89*r.hi ≤ 1000*r.iz ∧ 100*r.iz ≤ 9*r.lo ∧
      r.hi+6 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 3*r.hi*z.K ≤ 25*128*t ∧ 5*128*t ≤ r.lo*z.K)
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (r.minus (zP z)) (r.debit (zP z)) (tr z (r.k z) t) r.iz z.K t b
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  chkAux it.1 z && Core.shape z it.1 it.2 L R &&
  pays (Grid.extra z.K (it.1.lower z)) && pays (Grid.extra z.K it.2) &&
  antiCheck z.n (it.1.one (zP z)) && receipt z it.1 it.2 b
def validBook (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  accepts z L R && reaches (128*z.H) (128*z.lo) xs && xs.all (rowCheck z L R b)
end
section
variable {L R i j : ℕ} {x y : Pair} {b : Bool} {xs ys : List Item}
def localRead (z : OpeningGroup) (L R : ℕ) (b : Bool) (r : Row) (t : ℕ) (a d : Pair) :=
  chkAux r z && Core.shape z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t b
def resumeCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (i : ℕ) (x : Pair)
    (j : ℕ) (y : Pair) (xs : List Item) :=
  xs.all fun p =>
    let r := p.1
    let t := p.2
    decide (i ≤ (job (zP z) false).len (r.lower z) ∧ j ≤ (job z true).len t) &&
      localRead z L R b r t ((job (zP z) false).resume i x (r.lower z))
        ((job z true).resume j y t)
def RowsOK (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  xs.all (rowCheck z L R b) = true
theorem restart (hp : (job (zP z) false).Point i x) (hq : (job z true).Point j y)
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
    (hp : (job (zP z) false).Point ((job (zP z) false).len L) x)
    (hq : (job z true).Point ((job z true).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 14*S ≤ 10*z.W ∧ 0 < z.H) = true)
    (hv : z.valid = true) (hc : z.certificate = true) (hc' : (zP z).verified false = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hs,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
end
end SignedReflection.Reciprocal.S09.Core
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open SpectralChen.Intervals.Rows (V)
open Finset Real
set_option maxHeartbeats 5000000 in
private theorem product_lower12 {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r)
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
theorem omitted_product12 {m : ℕ} {S : Finset ℕ} {Z : ℝ}
    (hz : 12 ≤ Z) (hm : 0 < m) (hb : (m:ℝ) ≤ exp (17*Z))
    (hp : ∀ p ∈ S, p.Prime ∧ p ∣ m ∧ exp Z < (p:ℝ)) :
    0.999895 ≤ ∏ p ∈ S, (1-g p) := by
  have hsub : S ⊆ m.primeFactors := fun p h =>
    (hp p h).1.mem_primeFactors (hp p h).2.1 hm.ne'
  have hd : (∏ p ∈ S, p) ∣ m :=
    (prod_dvd_prod_of_subset S m.primeFactors (fun t : ℕ => t) hsub).trans
      (Nat.prod_primeFactors_dvd m)
  have hcnt : exp (S.card * Z) ≤ exp (17 * Z) := by
    rw [exp_nat_mul,←Finset.prod_const]
    apply le_trans (prod_le_prod₀ (fun _ _ => (exp_pos Z).le) (fun p h => (hp p h).2.2.le))
    rw [←Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hm hd)).trans hb
  have hcard := le_of_mul_le_mul_right (exp_le_exp.mp hcnt) (by linarith : 0 < Z)
  have hex : 162000 + 1 ≤ exp Z := by
    have he : (2.718:ℝ)^12 ≤ exp Z := by
      apply le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
        (by linarith only [exp_one_gt_d9] : (2.718:ℝ) ≤ exp 1) 12)
      rw [←exp_nat_mul]
      apply exp_le_exp.mpr
      push_cast
      linarith only [hz]
    apply le_trans _ he
    norm_num
  exact le_trans (by linarith only [hcard])
    (product_lower12 (r:=162000) (by norm_num) (fun p h => hex.trans (hp p h).2.2.le))
set_option maxHeartbeats 5000000 in
theorem reflected_survival12 {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 12 ≤ c.Z)
    (hb : 2*(c.b-c.Y) ≤ 17*c.Z) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ)
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (1.00011 * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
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
  have hm : 0.999895 ≤ ∏ p ∈ U \ T, (1-g p) := by
    obtain ⟨hq,hm⟩ := mem_product.mp ha
    obtain ⟨hr,hs'⟩ := mem_product.mp hm
    have hq' : a.1 ≤ c.Q := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hq).1)
    have hN : 0 < N := by omega
    have hn : (N:ℝ) ≤ exp c.b := (log_le_iff_le_exp (by positivity)).mp hl
    have hh : (a.1:ℝ) ≤ exp (c.b-2*c.Y) := (Nat.cast_le.mpr hq').trans
      (Nat.floor_le (exp_pos _).le)
    have hx : ((N*a.1:ℕ):ℝ) ≤ exp (17*c.Z) := by
      rw [Nat.cast_mul]
      apply (mul_le_mul hn hh (by positivity) (exp_pos _).le).trans
      rw [←exp_add,exp_le_exp]
      linarith
    apply omitted_product12 hz (Nat.mul_pos hN (mem_filter.mp hq).2.1.pos) hx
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
  have hmul : 1 ≤ 1.00011 * ∏ p ∈ U \ T, (1-g p) := by linarith only [hm]
  have hv' := deleted_eq hP (N*prod a)
  change prob (N*prod a) (P ++ seven) * (∏ p ∈ U, (1-g p)) = _ at hv'
  rw [← prod_sdiff hsub] at hv'
  rw [div_mul_eq_mul_div,le_div_iff₀ hq.2.2,←ht,←hv']
  have hprod : 0 ≤ prob (N*prod a) (P ++ seven) * V N c.z * (∏ p ∈ T, (1-g p)) :=
    mul_nonneg (mul_nonneg (hp.2.2.le.trans hp.1) (hv ▸ (hq.2.2.le.trans hq.1))) ht'
  change prob (N*prod a) (P ++ seven) * (V N c.z * ∏ p ∈ T, (1-g p)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hmul hprod]
end SpectralChen.Resolvent.Finite
namespace ChenTent
namespace Deep
open ChenTent.Medium
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s : ℕ} {L : ℝ}
theorem inc (i : ℕ) (hL : 135 ≤ L) : edge L i ≤ edge L (i+1) := by
  have h0 : 0 < L := by linarith
  unfold edge
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (by unfold num; omega)) h0.le) (by norm_num)
set_option maxHeartbeats 5000000 in
theorem delta (hL : 135 ≤ L) (i : ℕ) :
    rate i * (log (edge L (i+1)/(0.089*L)) - log (edge L i/(0.089*L))) ≤ charge i := by
  have h0 : 0 < L := by linarith
  have h₁ : 0 < edge L i := by unfold edge num; positivity
  have h₂ : 0 < edge L (i+1) := by unfold edge num; positivity
  have h₃ : 0 < (num i:ℝ) := by unfold num; positivity
  rw [←log_div (by positivity) (by positivity),div_div_div_cancel_right₀ (by positivity)]
  have he : edge L (i+1)/edge L i = (num (i+1):ℝ)/num i := by
    unfold edge
    field_simp
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left
    (logval_bound (by unfold num; omega) (by unfold num; omega)) (rate_pos i))
  rw [rate,div_mul_div_comm,charge,cost,Nat.cast_mul,pow_two]
set_option maxHeartbeats 5000000 in
lemma box (hL : 135 ≤ L) (hi : i < 733)
    (hl : edge L i < log q) (hu : log q ≤ edge L (i+1)) :
    unit L q ≤ rate i * (1/(q:ℝ)) := by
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
  have hd : (1:ℝ)/1000000000 ≤ (up D 1000000000:ℝ)/D := by
    rw [div_le_div_iff₀ (by norm_num) D_pos,one_mul,mul_comm]
    have hh := up_bound (a:=D) (b:=1000000000) (by norm_num)
    rw [div_le_iff₀ (by norm_num)] at hh
    simpa [mul_comm] using hh
  have hv := up_bound (a:=(logval 1000 (2000-num i)+up D 1000000000)*3000)
    (b:=3000-num (i+1)) (by exact_mod_cast (show 0 < 3000-num (i+1) by omega))
  change _ ≤ (ChenTent.Medium.raw i : ℝ) at hv
  rw [div_le_iff₀ (by exact_mod_cast (show 0 < 3000-num (i+1) by omega))] at hv
  push_cast [Nat.cast_sub (show num (i+1) ≤ 3000 by omega)] at hv
  have hr : (log ((B L q - L/3)/(L/3)) + 1/1000000000) * 3000 ≤
      rate i * (3000 - num (i+1)) := by
    refine (mul_le_mul_of_nonneg_right (add_le_add hg hd)
      (by norm_num : (0:ℝ) ≤ 3000)).trans ?_
    rw [rate,←add_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hv D_pos.le
  have h₂ : L * (3000 - num (i+1)) ≤ 3000 * B L q := by
    unfold edge at hu
    unfold B
    linarith only [hu]
  have h₃ : 0 ≤ rate i := div_nonneg (Nat.cast_nonneg _) D_pos.le
  unfold unit
  rw [←div_eq_mul_one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left hr h0.le,mul_le_mul_of_nonneg_left h₂ h₃]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
lemma cost_near :
    rate 0 * 0.002 + ∑ i ∈ range 733, charge i ≤ 0.56265 := by
  have ht : rate 0 ≤ 0.65 := by
    rw [rate,div_le_iff₀ D_pos]
    have hv : 100 * (ChenTent.Medium.raw 0:ℝ) ≤ 65 * D := by
      exact_mod_cast (show 100 * ChenTent.Medium.raw 0 ≤ 65 * D by decide +kernel)
    linarith only [hv]
  linarith only [price,ht]
end Deep
namespace Late
namespace Core.Chord
open Real Finset MeasureTheory SignedReflection.Targets SignedReflection.Reciprocal
variable {R b y w t u X : ℝ}
def Theta (u : ℝ) := ∀ x : ℝ, exp (u-2) ≤ x →
  0.99999*x ≤ thetaN 1 x ∧ thetaN 1 x ≤ 1.00001*x
def area (R m s b X t : ℝ) := -s*(2/3*t^3+(m-2*R)/2*t^2)+0.00003*b*X*t
theorem area_deriv (R m s b X t : ℝ) :
    HasDerivAt (area R m s b X) (-slope R m s t*t+0.00003*b*X) t := by
  convert (((((hasDerivAt_id' t).pow 3).const_mul (2/3)).add
    (((hasDerivAt_id' t).pow 2).const_mul ((m-2*R)/2))).const_mul (-s)).add
    ((hasDerivAt_id' t).const_mul (0.00003*b*X)) using 1
  · rfl
  · unfold slope
    norm_num
    ring
set_option maxHeartbeats 5000000 in
theorem poly_price (hθ : Theta u) (R m s : ℝ) (hy : exp (u-2) ≤ y) (hw : y ≤ w)
    (hR : w ≤ X) (hs : ∀ t ∈ Set.Icc y w, |slope R m s t| ≤ 3*b) :
    (∑ p ∈ Ioc ⌊y⌋₊ ⌊w⌋₊, poly R m s p * thetaWeight 1 p)
      ≤ poly R m s w * thetaN 1 w - poly R m s y * thetaN 1 y +
        (area R m s b X w - area R m s b X y) := by
  have hy' := (exp_pos _).trans_le hy
  have hR' := (hy'.trans_le hw).trans_le hR
  have hc : ContinuousOn (slope R m s) (Set.Icc y w) := by unfold slope; fun_prop
  have hd : deriv (poly R m s) = slope R m s := funext fun t => (poly_deriv R m s t).deriv
  have he := sum_mul_eq_sub_sub_integral_mul (thetaWeight 1) hy'.le hw
    (f := poly R m s) (fun t _ => (poly_deriv R m s t).differentiableAt)
    (by rw [hd]; exact hc.integrableOn_Icc)
  rw [hd] at he
  have hi : IntegrableOn (fun t => slope R m s t * thetaN 1 t) (Set.Icc y w) :=
    integrableOn_mul_sum_Icc (thetaWeight 1) hy'.le hc.integrableOn_Icc
  have hj : (∫ t in Set.Ioc y w, -(slope R m s t * thetaN 1 t)) ≤
      area R m s b X w - area R m s b X y := by
    refine integral_le_diff (V := fun t => -slope R m s t*t+0.00003*b*X)
      hw hi.neg (by unfold slope; fun_prop) (fun t _ => area_deriv R m s b X t) ?_
    intro t ht
    have hθ := hθ t (hy.trans ht.1)
    have h₁ : |thetaN 1 t-t| ≤ 0.00001*X := abs_le.mpr (by
      constructor <;> linarith only [ht.2,hR,hθ.1,hθ.2])
    have h₂ := hs t ht
    have h₃ := mul_le_mul h₂ h₁ (abs_nonneg _) ((abs_nonneg _).trans h₂)
    rw [← abs_mul] at h₃
    linarith only [(abs_le.mp h₃).1]
  rw [integral_neg] at hj
  rw [he]
  unfold thetaN at hj ⊢
  linarith only [hj]
lemma room (hR : exp u ≤ R) : 4*exp (u-2) ≤ R := by
  have h : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have h₁ := mul_le_mul h h (by norm_num) (exp_pos _).le
  exact (show 4*exp (u-2) ≤ exp 1*exp 1*exp (u-2) by
    linarith only [mul_le_mul_of_nonneg_right h₁ (exp_pos (u-2)).le]).trans
    (by rw [←exp_add,←exp_add,show 1+1+(u-2)=u by ring]; exact hR)
set_option maxHeartbeats 5000000 in
theorem slab_price (hθ : Theta u) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp u ≤ R) :
    slab R b ≤ 2*b^3 + 0.00006*b^2*R := by
  have he := room hR
  have h₁ := poly_price (X:=R) (b:=b) (y:=R-3*b) (w:=R-2*b) hθ R (3*b) (-1)
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  have h₂ := poly_price (X:=R) (b:=b) (y:=R-2*b) (w:=R-b) hθ R b 1
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold poly area
  ring
def slabJ (R b : ℝ) :=
    (∑ p ∈ Ioc ⌊R-3*b⌋₊ ⌊R-2*b⌋₊,
      poly (R-4158/2773*b) (3*b-4158/2773*b) (-2.773) p * thetaWeight 1 p)
    + ∑ p ∈ Ioc ⌊R-2*b⌋₊ ⌊R-b⌋₊,
      poly (R-808/1098*b) (b-808/1098*b) 1.098 p * thetaWeight 1 p
set_option maxHeartbeats 5000000 in
theorem slabJ_price (hθ : Theta u) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp u ≤ R) :
    slabJ R b ≤ 10003/6000*b^3 + 0.00009*b^2*R := by
  have he := room hR
  have h₁ := poly_price (X:=R) (b:=2*b) (y:=R-3*b) (w:=R-2*b) hθ
      (R-4158/2773*b) (3*b-4158/2773*b) (-2.773)
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  have h₂ := poly_price (X:=R) (b:=b) (y:=R-2*b) (w:=R-b) hθ
      (R-808/1098*b) (b-808/1098*b) 1.098
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold poly area
  ring
end Core.Chord
namespace Deep
open Real Finset MeasureTheory SignedReflection.Targets SignedReflection.Reciprocal
open scoped ArithmeticFunction
variable {a R b y w x u : ℝ} {p : ℕ}
set_option maxHeartbeats 5000000 in
lemma theta_34_nat (g : GRH) (hu : 34 ≤ u) :
    0.99999 * exp u ≤ thetaN 1 (exp u) ∧ thetaN 1 (exp u) ≤ 1.00001 * exp u := by
  have he : (2:ℝ)*10^7 ≤ exp (34/2) := calc
    _ ≤ (2.7:ℝ)^17 := by norm_num
    _ ≤ (exp 1)^17 := by gcongr; linarith only [exp_one_gt_d9]
    _ = exp (↑(17:ℕ)*1) := (exp_nat_mul 1 17).symm
    _ ≤ _ := exp_le_exp.mpr (by norm_num)
  have h₀ : rel 34 ≤ 0.0000024 := by
    rw [rel,neg_div, exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)]
    linarith only [he]
  have h₁ := (rel_decreasing (by norm_num) hu).trans h₀
  have h₂ : exp (u/2) * u^2 ≤ 0.00006 * exp u := by
    rw [rel,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (by norm_num),div_le_iff₀ (exp_pos _)] at h₁
    have hx : exp (u/2) * exp (u/2) = exp u := by rw [← exp_add,add_halves]
    linarith only [hx,mul_le_mul_of_nonneg_left h₁ (exp_pos (u/2)).le]
  have h₃ := abs_le.mp (psi_error g (by linarith : 9 ≤ u))
  have h₄ := Chebyshev.psi_sub_theta_le (one_le_exp_iff.mpr (by linarith : 0 ≤ u))
  have h₅ := Chebyshev.theta_le_psi (exp u)
  have hψ : Chebyshev.psi (exp u) = psi (exp u) := by
    rw [psi,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),ArithmeticFunction.map_zero,zero_add]
    rfl
  rw [hψ,sqrt_exp,log_exp] at h₄
  rw [hψ] at h₅
  obtain ⟨hl,hr⟩ := theta_delete 1 (by decide) (exp u)
  rw [Nat.cast_one,log_one,add_zero] at hr
  have h₆ : 34 * (exp (u/2) * u) ≤ exp (u/2) * u^2 := by
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ exp (u/2) * u by
      have : 0 < u := by linarith
      positivity)]
  have h₇ : u ≤ exp (u/2) * u := le_mul_of_one_le_left (by linarith)
    (one_le_exp_iff.mpr (by linarith))
  constructor <;> linarith only [hl,hr,h₃.1,h₃.2,h₂,h₄,h₅,h₆,h₇,exp_pos u]
lemma theta_34 (g : GRH) (hu : 34 ≤ u) (hx : exp u ≤ x) :
    0.99999 * x ≤ thetaN 1 x ∧ thetaN 1 x ≤ 1.00001 * x := by
  have hx₀ := (exp_pos _).trans_le hx
  have hlog := (le_log_iff_exp_le hx₀).mpr hx
  simpa only [exp_log hx₀] using theta_34_nat g (hu.trans hlog)
theorem theta_uniform (g : GRH) (hu : 36 ≤ u) (x : ℝ) (hx : exp (u-2) ≤ x) :
    0.99999*x ≤ thetaN 1 x ∧ thetaN 1 x ≤ 1.00001*x := by
  obtain ⟨hl,hr⟩ := theta_34 g (show 34 ≤ u-2 by linarith) hx
  constructor <;> linarith only [hl,hr]
end Deep
end Late
end ChenTent
namespace SignedReflection.Reciprocal.S09
namespace Ratio
open Real Targets Finset SpectralChen.Intervals.Rows.Ordered
open scoped ArithmeticFunction
variable {x y z : ℝ} {t : ℕ}
set_option maxHeartbeats 5000000 in
theorem prime_interval_deep (g : GRH) (hz : 9.875 ≤ z) (ht : 80 ≤ t) (he : (t:ℝ) ≤ exp (z/2))
    (hx : z ≤ x) (hy : 17 ≤ y) (hxy : x ≤ y) :
    log (y/x) - budget z t ≤
      ∑ p ∈ (Ioc ⌊exp x⌋₊ ⌊exp y⌋₊).filter Nat.Prime, 1/(p:ℝ) := by
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < y := by linarith
  have hx₁ := one_lt_exp_iff.mpr hx₀
  have hxy' := exp_le_exp.mpr hxy
  have hs : t^2 ≤ ⌊exp x⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    exact (le_sqrt (by positivity) (by positivity)).mp
      (le_trans he (by rw [sqrt_exp]; exact exp_le_exp.mpr (by linarith)))
  have hw := psi_to_prime ht hs (Nat.floor_mono hxy')
  rw [abel_one hx₁ hxy'] at hw
  have hi := Anchor.integral_lower g hx₁ (by rw [log_exp]; linarith) hxy'
  rw [M,M,log_exp,log_exp,sqrt_exp,div_eq_mul_inv 0.12,←exp_neg,←neg_div] at hi
  have h₁ := (abs_le.mp (point_error g (show 9.7 ≤ x by linarith))).2
  have h₂ := (abs_le.mp (point_error g (show 9.7 ≤ y by linarith))).1
  have ht₀ : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  obtain ⟨h₃,h₄⟩ := decay ht₀ (by linarith : 2 ≤ z) he hx
  have h₅ := (decay (by norm_num : (0:ℝ)<4800) (by norm_num) root17 hy).1
  rw [budget,log_div hy₀.ne' hx₀.ne']
  simp only [div_eq_mul_inv _ (t:ℝ)] at h₃ h₄ ⊢
  linarith only [hw,hi,h₁,h₂,h₃,h₄,h₅]
open Clock SpectralChen.Resolvent
lemma gap_ge_deep (hx : 9.875 ≤ x) (p : ℕ) (hp : p ∈ gap x y) : 3 ≤ p := by
  exact_mod_cast (show (3:ℝ) ≤ p by linarith only [(gap_mem.mp hp).1.1,hx,add_one_le_exp x])
set_option maxHeartbeats 5000000 in
lemma quotient_deep (hx : 9.875 ≤ x) (hxy : x ≤ y) :
    v (P y ++ seven) = W (gap x y) * v (P x ++ seven) := by
  have hu : 9.875 ≤ x := by linarith
  let s := (P x ++ seven).toFinset
  let u := (P y ++ seven).toFinset
  have hs (p : ℕ) : p ∈ s ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp x :=
    List.mem_toFinset.trans (Grid.mem_P_seven hu)
  have hu' (p : ℕ) : p ∈ u ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp y :=
    List.mem_toFinset.trans (Grid.mem_P_seven (hu.trans hxy))
  have hsub : s ⊆ u := by
    intro p hp
    obtain ⟨a,b,c⟩ := (hs _).mp hp
    exact (hu' _).mpr ⟨a,b,c.trans (exp_le_exp.mpr hxy)⟩
  have hd : gap x y = u \ s := by
    ext p
    rw [mem_sdiff,hs,hu']
    constructor
    · intro hp
      obtain ⟨⟨a,b⟩,c⟩ := gap_mem.mp hp
      exact ⟨⟨c,gap_ge_deep hx _ hp,b⟩,fun h => a.not_ge h.2.2⟩
    rintro ⟨⟨a,b,c⟩,h⟩
    exact gap_mem.mpr ⟨⟨lt_of_not_ge (fun he => h ⟨a,b,he⟩),c⟩,a⟩
  rw [v_eq_W,v_eq_W,hd]
  exact (prod_sdiff hsub (f:=fun p : ℕ => 1-1/((p:ℝ)-1))).symm
lemma value_pos_deep (g : GRH) (hx : 9.875 ≤ x) : 0 < value x := by
  have hx₀ : 0 < x := by linarith
  exact mul_pos hx₀ ((by positivity : 0 < (0.738:ℝ)/x).trans_le
    (Grid.v_lower g (by linarith)))
lemma log_diff_deep (g : GRH) (hx : 9.875 ≤ x) (hxy : x ≤ y) :
    log (value y) - log (value x) = log (y/x) + log (W (gap x y)) := by
  have h₁ : 0 < x := by linarith
  have h₂ := h₁.trans_le hxy
  have h₃ : 0 < v (P x ++ seven) := (by positivity : 0 < (0.738:ℝ)/x).trans_le
    (Grid.v_lower g (by linarith))
  have h₄ := W_pos (gap_ge_deep (y:=y) hx)
  rw [value,value,quotient_deep hx hxy,log_mul h₂.ne' (mul_pos h₄ h₃).ne',
    log_mul h₄.ne' h₃.ne',log_mul h₁.ne' h₃.ne',log_div h₂.ne' h₁.ne']
  ring
lemma forward_deep (g : GRH) (hz : 9.875 ≤ z) (ht : 80 ≤ t) (he : (t:ℝ) ≤ exp (z/2))
    (hx : z ≤ x) (hy : 17 ≤ y) (hxy : x ≤ y) :
    log (value y) - log (value x) ≤ budget z t := by
  rw [log_diff_deep g (hz.trans hx) hxy]
  have h := prime_interval_deep g hz ht he hx hy hxy
  have hw := log_W_upper (gap x y) (gap_ge_deep (hz.trans hx))
  unfold gap at hw ⊢
  linarith only [h,hw]
variable {ε : ℝ}
set_option maxHeartbeats 5000000 in
theorem ratio_deep (g : GRH) (hz : 9.875 ≤ z) (ht : 80 ≤ t) (he : (t:ℝ) ≤ exp (z/2))
    (hx : z ≤ x) (hy : 17 ≤ y) (hl : 0.00031 ≤ ε) (hu : budget z t ≤ ε) :
    (1-ε)*value y ≤ value x := by
  have hx₀ := value_pos_deep g (hz.trans hx)
  have hy₀ := value_pos_deep g (show 9.875 ≤ y by linarith)
  have h : log (value y) - log (value x) ≤ ε := by
    rcases le_total x y with ho|ho
    · exact (forward_deep g hz ht he hx hy ho).trans hu
    · exact (backward g hy ho).trans hl
  refine (mul_le_mul_of_nonneg_right (show 1-ε ≤ exp (-ε) by linarith [add_one_le_exp (-ε)])
    hy₀.le).trans ?_
  rw [←log_le_log_iff (mul_pos (exp_pos _) hy₀) hx₀,
    log_mul (exp_pos _).ne' hy₀.ne',log_exp]
  linarith only [h]
lemma ratio12 (g : GRH) (hx : 12 ≤ x) (hy : 17 ≤ y) :
    (1-0.00282)*value y ≤ value x := by
  apply ratio_deep (z:=12) (t:=403) g (by norm_num) (by decide) _ hx hy (by norm_num)
    (by norm_num [budget,power_fee])
  simpa only [Nat.cast_ofNat] using root_cert 12 403 (by norm_num)
lemma ratio11 (g : GRH) (hx : 11 ≤ x) (hy : 17 ≤ y) :
    (1-0.00488)*value y ≤ value x := by
  apply ratio_deep (z:=11) (t:=244) g (by norm_num) (by decide) _ hx hy (by norm_num)
    (by norm_num [budget,power_fee])
  simpa only [Nat.cast_ofNat] using root_cert 11 244 (by norm_num)
end Ratio
section
open SpectralChen.Resolvent SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos)
open SignedReflection.Reciprocal.Clock (P)
open Real Targets
variable {M ξ A : ℝ}
def scale12 (N : ℕ) (c : Cell) := 1.00011*V N c.z/v (P c.Z ++ seven)
lemma scale12_pos (G : GRH) (c : Cell) (hz : 12 ≤ c.Z) (N : ℕ) :
    1 ≤ scale12 N c := by
  have hc : 9.875 ≤ c.Z := by linarith
  rw [scale12,le_div_iff₀ (vpos G hc),one_mul]
  have hh : v (P c.Z ++ seven) ≤ V N c.z := Grid.v_le_V hc N
  exact hh.trans (le_mul_of_one_le_left (V_pos N c.z).le (by norm_num))
set_option maxHeartbeats 5000000 in
theorem scale_relative_deep (G : GRH) (c : Cell) (hz : 12 ≤ c.Z) (hx : 17 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) {a b e : ℝ}
    (hb : 0 ≤ b) (h : a ≤ b * (1-e))
    (h₁ : (1-e)*Ratio.value ξ ≤ Ratio.value c.Z) :
    a*V N c.z/v (P c.Z ++ seven) * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      b*M*c.Z/ξ*(1+A) := by
  have hξ : 0 < ξ := by linarith
  have hv := V_pos N c.z
  have hw := vpos G (by linarith : 9.875 ≤ c.Z)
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
theorem scale12_ratio (G : GRH) (c : Cell) (hz : 12 ≤ c.Z) (hx : 17 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) :
    scale12 N c * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      1.00295*M*c.Z/ξ*(1+A) :=
  scale_relative_deep (a:=1.00011) (b:=1.00295) (e:=0.00282)
    G c hz hx hm ha N (by norm_num) (by norm_num) (Ratio.ratio12 G hz hx)
end
section
open Real Finset Targets SpectralChen.Intervals.Rows.Ordered
variable {u v e : ℝ}
set_option maxHeartbeats 5000000 in
lemma t2_closed (hu : 9.875 ≤ u) (huv : u ≤ v)
    (hc : ∀ x, Grid.base ≤ x → x ≤ v → Grid.Cap x v e)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + e := by
  have hu₀ : 0 < u := by linarith
  have hv₀ := hu₀.trans_le huv
  rw [log_div hv₀.ne' hu₀.ne']
  by_contra! hn
  let δ := (∑ p ∈ s, 1/(p:ℝ)) - (log v-log u+e)
  have hd : 0 < δ := sub_pos.mpr hn
  let x := max Grid.base (u*exp (-δ/2))
  have hx : x < u := max_lt (by linarith [Grid.base_bounds.2])
    (mul_lt_of_lt_one_right hu₀ (exp_lt_one_iff.mpr (by linarith)))
  have ha := hc x (le_max_left _ _) (hx.le.trans huv) s (fun p hp =>
    ⟨(hs p hp).1,(exp_lt_exp.mpr hx).trans_le (hs p hp).2.1,(hs p hp).2.2⟩)
  have hb := log_le_log (by positivity : 0 < u*exp (-δ/2))
    (show u*exp (-δ/2) ≤ x from le_max_right _ _)
  rw [log_mul hu₀.ne' (exp_pos _).ne',log_exp] at hb
  unfold δ at hb
  linarith only [hn,ha,hb]
set_option maxHeartbeats 5000000 in
lemma t2_cap (g : GRH) (hv : 17 ≤ v) (he : 0.04*v*exp (-v/2) ≤ e)
    (x : ℝ) (hx : Grid.base ≤ x) (hxv : x ≤ v) : Grid.Cap x v (0.001123+e) := by
  have hv₀ : 0 < v := by linarith
  have hs : Grid.stop ≤ v := by linarith [Grid.stop_bounds.2]
  have htail {y : ℝ} (hy : Grid.stop ≤ y) (hyv : y ≤ v) :
      Grid.Cap y v (0.000972+e) := by
    intro s h
    have hy₀ : 0 < y := by linarith [Grid.stop_bounds.1]
    have ht := envelope g (show start ≤ y by linarith [Grid.stop_bounds.1,start_bounds.2])
      hyv s (fun p hp => ⟨(h p hp).1,(h p hp).2.1.le,(h p hp).2.2⟩)
    rw [log_div hv₀.ne' hy₀.ne'] at ht
    obtain ⟨a,b,c⟩ := Grid.decay hy
    linarith only [a,b,c,ht,he]
  intro s h
  rcases le_total Grid.stop x with hi|hi
  · exact (htail hi hxv s h).trans (by linarith)
  have he' : log (↑(439999:ℕ):ℝ) = Grid.stop := by norm_num [Grid.stop]
  let a := s.filter (fun p : ℕ => (p:ℝ) ≤ exp Grid.stop)
  let b := s.filter (fun p : ℕ => ¬(p:ℝ) ≤ exp Grid.stop)
  have h₁ := Grid.finish.peak x hx (hi.trans_eq he'.symm) a (by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    rw [he']
    exact ⟨(h p hp).1,(h p hp).2.1,hp'⟩)
  rw [he'] at h₁
  have h₂ := htail le_rfl hs b (by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact ⟨(h p hp).1,not_le.mp hp',(h p hp).2.2⟩)
  have hj : (∑ p ∈ a, 1/(p:ℝ)) + (∑ p ∈ b, 1/(p:ℝ)) = ∑ p ∈ s, 1/(p:ℝ) :=
    sum_filter_add_sum_filter_not _ _ _
  unfold Grid.scale at h₁
  push_cast at h₁
  linarith only [h₁,h₂,hj]
theorem t2_grid (g : GRH) (hu : 9.875 ≤ u) (huv : u ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.002 :=
  t2_closed hu huv (fun _ hx hy => Grid.cap g hx hy) s hs
theorem t2_grid_far (g : GRH) (hu : 9.875 ≤ u) (huv : u ≤ v) (hv : 17 ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 0.001265 := by
  have ha := (Ratio.decay (by norm_num : (0:ℝ)<4800) (by norm_num) Ratio.root17 hv).1
  have hb : 0.04*v*exp (-v/2) ≤ 0.000142 := by linarith only [ha]
  exact (t2_closed hu huv (t2_cap g hv hb) s hs).trans_eq (by ring)
end
end SignedReflection.Reciprocal.S09
namespace ChenTent
namespace Deep
open ChenTent.Medium
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s : ℕ} {L : ℝ}
def under (L : ℝ) (S : Finset ℕ) (i : ℕ) := S.filter fun p : ℕ => log p ≤ edge L i
def mass (L : ℝ) (S : Finset ℕ) (i : ℕ) := ∑ p ∈ under L S i, 1/(p:ℝ)
def target (L : ℝ) (S : Finset ℕ) (i : ℕ) := ∑ p ∈ under L S i, unit L p
def spare (L : ℝ) (S : Finset ℕ) (i : ℕ) :=
  log (edge L i/(0.089*L)) + 0.002 - mass L S i
variable {S : Finset ℕ}
set_option maxHeartbeats 5000000 in
lemma spare_pos (g : GRH) (hL : 135 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p)
    (i : ℕ) : 0 ≤ spare L S i := by
  have h₀ : 0 < L := by linarith
  have hu : 9.875 ≤ 0.089*L := by linarith
  have hv : 0.089*L ≤ edge L i := by
    rw [← start]
    exact monotone_nat_of_le_succ (fun k => inc k hL) (Nat.zero_le _)
  have hh := SignedReflection.Reciprocal.S09.t2_grid g hu hv (under L S i)
    (fun p hp => by
      obtain ⟨hm,hu⟩ := mem_filter.mp hp
      obtain ⟨hpr,hp'⟩ := hs p hm
      have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      exact ⟨hpr,(le_log_iff_exp_le h₁).mp hp'.le,(log_le_iff_le_exp h₁).mp hu⟩)
  unfold spare mass
  linarith only [hh]
lemma box_sum (hL : 135 ≤ L) (hi : i < 733) (S : Finset ℕ) :
    target L S (i+1) - target L S i ≤ rate i * (mass L S (i+1) - mass L S i) := by
  simp only [target, mass, under, sum_filter, ← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro q _
  by_cases hq : log q ≤ edge L i
  · simp [hq,hq.trans (inc _ hL)]
  by_cases hq' : log q ≤ edge L (i+1)
  · simpa [hq,hq'] using box (q:=q) hL hi (lt_of_not_ge hq) hq'
  simp [hq,hq']
set_option maxHeartbeats 5000000 in
lemma grid_step (g : GRH) (hL : 135 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p)
    (k : ℕ) (hk : k ≤ 733) :
    target L S k + rate k * spare L S k ≤
      rate 0 * 0.002 + ∑ i ∈ range k, charge i := by
  induction k with
  | zero =>
    have he : under L S 0 = ∅ := by
      rw [under,start]
      exact filter_eq_empty_iff.mpr fun p hp => (hs p hp).2.not_ge
    have hh : 0.089 * L ≠ 0 := by linarith
    simp [target,spare,mass,he,start,div_self hh]
  | succ k ih =>
    have hi : k < 733 := hk
    have h₀ := mul_le_mul_of_nonneg_right (rates hi) (spare_pos g hL hs (k+1))
    apply le_trans (add_le_add le_rfl h₀)
    rw [sum_range_succ]
    have h₁ := ih hi.le
    unfold spare at h₁ ⊢
    linarith only [h₁,box_sum hL hi S,delta hL k]
theorem grid (g : GRH) (hL : 135 ≤ L) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p ∧ log p ≤ L/3) :
    ∑ q ∈ S, unit L q ≤ rate 0 * 0.002 + ∑ i ∈ range 733, charge i := by
  have hr : ∀ p ∈ S, Nat.Prime p ∧ 0.089*L < log p :=
    fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩
  have htt : under L S 733 = S := by
    rw [under,finish]
    exact filter_true_of_mem fun p hp => (hs p hp).2.2
  have hm := grid_step g hL hr 733 le_rfl
  have h := (le_add_of_nonneg_right (mul_nonneg (rate_pos _) (spare_pos g hL hr 733))).trans hm
  rwa [target,htt] at h
end Deep
namespace Late.Core.Chord
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
section
variable {a R t x u : ℝ} {p : ℕ}
lemma log_34 : -0.29 ≤ log (3/4) := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<((3/4)^5*2^2)⁻¹)
  rw [log_inv,log_mul (by norm_num) (by norm_num),log_pow,log_pow] at h
  push_cast at h
  linarith only [h,log_two_lt_d9]
lemma log_12 : -0.694 ≤ log (1/2) := by
  rw [log_div (by norm_num) (by norm_num),log_one]
  linarith only [log_two_lt_d9]
lemma log_14 : -1.387 ≤ log (1/4) := by
  rw [show (1:ℝ)/4 = (1/2)^2 by norm_num,log_pow,log_div (by norm_num) (by norm_num),log_one]
  push_cast
  linarith only [log_two_lt_d9]
set_option maxHeartbeats 5000000 in
lemma below (ht : 1 ≤ t) (ht' : t ≤ 2) (hx : 1-t/4 ≤ x) :
    -log x * t ≤ 1.098*t - 0.808 := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 3/4)) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 1/2))
    (sub_nonneg.mpr ht') (sub_nonneg.mpr ht) (by ring)
  simp only [smul_eq_mul] at h
  have hs : -log x ≤ 0.404*t-0.114 := by
    have he : (2-t)*(3/4)+(t-1)*(1/2) = 1-t/4 := by ring
    rw [he] at h
    linarith only [h,log_le_log (by linarith : 0 < 1-t/4) hx,
      mul_le_mul_of_nonneg_left log_34 (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left log_12 (sub_nonneg.mpr ht)]
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ t by linarith),
    mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ht)]
set_option maxHeartbeats 5000000 in
lemma above (ht : 2 ≤ t) (ht' : t ≤ 3) (hx : 1-t/4 ≤ x) :
    -log x * t ≤ 2.773*t - 4.158 := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 1/2)) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 1/4))
    (sub_nonneg.mpr ht') (sub_nonneg.mpr ht) (by ring)
  simp only [smul_eq_mul] at h
  have hs : -log x ≤ 0.693*t-0.692 := by
    have he : (3-t)*(1/2)+(t-2)*(1/4) = 1-t/4 := by ring
    rw [he] at h
    linarith only [h,log_le_log (by linarith : 0 < 1-t/4) hx,
      mul_le_mul_of_nonneg_left log_12 (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left log_14 (sub_nonneg.mpr ht)]
  linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ t by linarith),
    mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ht)]
def C (t : ℝ) := (if t ≤ 2 then 1.098*t-0.808 else 2.773*t-4.158) *
    max 0 (min (t-1) (3-t)) / 3
def J (a x : ℝ) := C ((1-x)/a)
def test (u a R : ℝ) (p : ℕ) :=
    (H a (p/R) + J a (p/R)/(2*u))*thetaWeight 1 p
lemma C_zero (h : t ≤ 1 ∨ 3 ≤ t) : C t = 0 := by
  have hm : min (t-1) (3-t) ≤ 0 := by
    rcases h with h|h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  rw [C,max_eq_left hm,mul_zero,zero_div]
lemma C_left (h : 1 ≤ t) (h' : t ≤ 2) : C t = (1.098*t-0.808)*(t-1)/3 := by
  rw [C,ite_eq_left h',min_eq_left (by linarith),max_eq_right (by linarith)]
lemma C_right (h : 2 ≤ t) (h' : t ≤ 3) : C t = (2.773*t-4.158)*(3-t)/3 := by
  rw [C,min_eq_right (by linarith),max_eq_right (by linarith)]
  split
  · have : t=2 := by linarith
    rw [this]
    norm_num
  rfl
lemma J_nonneg (a x : ℝ) : 0 ≤ J a x := by
  let t := (1-x)/a
  change 0 ≤ C t
  by_cases h : t ≤ 1 ∨ 3 ≤ t
  · rw [C_zero h]
  push Not at h
  rcases le_total t 2 with ht|ht
  · rw [C_left h.1.le ht]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  rw [C_right ht h.2.le]
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
lemma J_zero (hz : H a x = 0) : J a x = 0 := by
  unfold H shape at hz
  rw [div_eq_zero_iff] at hz
  rcases hz with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact C_zero (Or.inl (by linarith))
    rw [J,C,h,mul_zero,zero_div]
  norm_num at h
set_option maxHeartbeats 5000000 in
lemma chord (ha : Band a) (x : ℝ) : -log x * H a x ≤ J a x := by
  let t := (1-x)/a
  change -log x * shape t ≤ C t
  by_cases h : t ≤ 1 ∨ 3 ≤ t
  · rw [C_zero h,shape_zero h,mul_zero]
  push Not at h
  have hx : 1-t/4 ≤ x := by
    have he : t*a = 1-x := div_mul_cancel₀ _ ha.pos.ne'
    linarith only [he,mul_le_mul_of_nonneg_left ha.hi (show 0 ≤ t by linarith)]
  rcases le_total t 2 with ht|ht
  · rw [shape_left h.1.le ht,C_left h.1.le ht]
    linarith only [mul_le_mul_of_nonneg_right (below h.1.le ht hx) (sub_nonneg.mpr h.1.le)]
  rw [shape_right ht h.2.le,C_right ht h.2.le]
  linarith only [mul_le_mul_of_nonneg_right (above ht h.2.le hx) (sub_nonneg.mpr h.2.le)]
theorem test_zero_of_H (hz : H a (p/R) = 0) : test u a R p = 0 := by
  rw [test,J_zero hz,hz,zero_div,zero_add,zero_mul]
theorem test_zero (ha : Band a) (hR : 0 < R) (h : R ≤ p) : test u a R p = 0 :=
  test_zero_of_H (end_zero ha hR h)
end
section
variable {a R t : ℝ}
theorem J_poly_left (ha : 0 < a) (hR : 0 < R) (hl : R-3*(a*R) ≤ t)
    (hr : t ≤ R-2*(a*R)) :
    J a (t/R) * (3*(a*R)^2) = poly (R-4158/2773*(a*R)) (3*(a*R)-4158/2773*(a*R)) (-2.773) t := by
  have h₁ : 2 ≤ (1-t/R)/a := by
    apply (le_div_iff₀ ha).mpr
    linarith only [(div_le_iff₀ hR).mpr (show t ≤ (1-2*a)*R by linarith only [hr])]
  have h₂ : (1-t/R)/a ≤ 3 := by
    apply (div_le_iff₀ ha).mpr
    linarith only [(le_div_iff₀ hR).mpr (show (1-3*a)*R ≤ t by linarith only [hl])]
  rw [J,C_right h₁ h₂,poly]
  field_simp
  ring
theorem J_poly_right (ha : 0 < a) (hR : 0 < R) (hl : R-2*(a*R) ≤ t)
    (hr : t ≤ R-a*R) :
    J a (t/R) * (3*(a*R)^2) = poly (R-808/1098*(a*R)) (a*R-808/1098*(a*R)) 1.098 t := by
  have h₁ : 1 ≤ (1-t/R)/a := by
    apply (le_div_iff₀ ha).mpr
    linarith only [(div_le_iff₀ hR).mpr (show t ≤ (1-a)*R by linarith only [hr])]
  have h₂ : (1-t/R)/a ≤ 2 := by
    apply (div_le_iff₀ ha).mpr
    linarith only [(le_div_iff₀ hR).mpr (show (1-2*a)*R ≤ t by linarith only [hl])]
  rw [J,C_left h₁ h₂,poly]
  field_simp
  ring
set_option maxHeartbeats 5000000 in
theorem theta_slabJ (ha : Band a) (hR : 0 < R) (S : Finset ℕ) :
    (∑ p ∈ S, J a (p/R)*thetaWeight 1 p)*(3*(a*R)^2) ≤ slabJ R (a*R) := by
  let U := R-3*(a*R)
  let V := R-2*(a*R)
  let W := R-a*R
  have ha' := ha.pos
  have hu : 0 ≤ U := by
    unfold U
    linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le,hR]
  have hv : 0 ≤ V := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le,hR]
  have hw : 0 ≤ W := by
    unfold W
    linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le,hR]
  let F := fun p : ℕ => J a (p/R)*thetaWeight 1 p * (3*(a*R)^2)
  have hf (p : ℕ) : 0 ≤ F p :=
    mul_nonneg (mul_nonneg (J_nonneg _ _) (theta_nonneg _)) (by positivity)
  let T := S.filter fun p : ℕ => H a (p/R) ≠ 0
  have he : ∑ p ∈ S, F p = ∑ p ∈ T, F p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp h
    have hz : H a (p/R) = 0 := by
      by_contra hn
      exact h (mem_filter.mpr ⟨hp,hn⟩)
    simp [F,J_zero hz]
  have ht : ∀ p ∈ T, U < p ∧ (p:ℝ) < W := fun p h =>
    first_nonzero ha hR (mem_filter.mp h).2
  rw [sum_mul]
  change ∑ p ∈ S, F p ≤ _
  rw [he,←sum_filter_add_sum_filter_not T (fun p : ℕ => (p:ℝ) ≤ V)]
  unfold slabJ
  apply add_le_add
  · refine (sum_le_sum_of_subset_of_nonneg (t:=Ioc ⌊U⌋₊ ⌊V⌋₊) ?_
      (fun p _ _ => hf p)).trans_eq ?_
    · intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(Nat.floor_lt hu).mpr (ht p h).1,Nat.le_floor h'⟩
    · refine sum_congr rfl fun p hp => ?_
      obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
      unfold F
      rw [mul_right_comm,J_poly_left ha' hR ((Nat.floor_lt hu).mp hl).le
        ((Nat.cast_le.mpr hr).trans (Nat.floor_le hv))]
  refine (sum_le_sum_of_subset_of_nonneg (t:=Ioc ⌊V⌋₊ ⌊W⌋₊) ?_
    (fun p _ _ => hf p)).trans_eq ?_
  · intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hv).mpr (not_le.mp h'),Nat.le_floor (ht p h).2.le⟩
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
    unfold F
    rw [mul_right_comm,J_poly_right ha' hR ((Nat.floor_lt hv).mp hl).le
      ((Nat.cast_le.mpr hr).trans (Nat.floor_le hw))]
end
section
variable {u R b : ℝ}
lemma middle (hθ : Theta u) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp u ≤ R) :
    0.99999*(R-2*b) ≤ thetaN 1 (R-2*b) :=
  (hθ _ (by linarith only [room hR,hb,hc])).1
theorem half_price (hθ : Theta u) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp u ≤ R) :
    ∑ p ∈ Ioc ⌊R-2*b⌋₊ ⌊R-b⌋₊, poly R b 1 p * thetaWeight 1 p ≤
      5/6*b^3 + 0.00005*b^2*R := by
  have he := room hR
  have h := poly_price (X:=R) (b:=b) (y:=R-2*b) (w:=R-b) hθ R b 1
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  refine h.trans ?_
  unfold poly area
  linarith only [mul_le_mul_of_nonneg_left (middle hθ hb hc hR) (sq_nonneg b),
    pow_nonneg hb.le 3]
set_option maxHeartbeats 5000000 in
theorem halfJ_price (hθ : Theta u) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp u ≤ R) :
    ∑ p ∈ Ioc ⌊R-2*b⌋₊ ⌊R-b⌋₊,
      poly (R-808/1098*b) (b-808/1098*b) 1.098 p * thetaWeight 1 p ≤
      0.511*b^3 + 0.000044*b^2*R := by
  have he := room hR
  have h := poly_price (X:=R) (b:=b) (y:=R-2*b) (w:=R-b) hθ
      (R-808/1098*b) (b-808/1098*b) 1.098
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  refine h.trans ?_
  unfold poly area
  linarith only [mul_le_mul_of_nonneg_left (middle hθ hb hc hR) (sq_nonneg b),
    pow_nonneg hb.le 3,mul_nonneg (sq_nonneg b) ((exp_pos _).le.trans hR)]
end
section
variable {a R u : ℝ}
set_option maxHeartbeats 5000000 in
theorem test_sum_general (hθ : Theta u) (ha : Band a) (hu : 0 < u) (hR : 0 < R)
    (S : Finset ℕ) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test u a R p) ≤ (1.00012 + 0.833764/(2*u))/6*R := by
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
    exact (add_le_add h₁ (div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ 2*u))).trans_eq
      (by ring)
  rw [sum_eq_zero (fun p hp => test_zero ha hR ((not_le.mp h).trans (hs p hp)).le)]
  positivity
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
set_option maxHeartbeats 5000000 in
lemma symmetric (d : Cell) (hv : Band (alpha N)) (hn : 0 < N) (hq : q.Prime) (hb : 0 ≤ B (log N) q)
    (hu : 0 < u) (hr : r.Prime) (hs : s.Prime) (hrL : u ≤ log r) (hsL : u ≤ log s) :
    B (log N) q * (d.G (log r) * d.G (log s) * H (alpha N) ((q:ℝ)*r*s/N)) ≤
      test u (alpha N) (scale N q r) s + test u (alpha N) (scale N q s) r := by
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
  have hm : J (alpha N) x ≤ J (alpha N) x/(2*u)*(log r+log s) := by
    calc
      _ = J (alpha N) x/(2*u)*(2*u) := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hrL,hsL])
        (div_nonneg (J_nonneg _ _) (by positivity))
  rw [he]
  linarith only [chord hv x,hm]
end
section
variable {u R a : ℝ} {S : Finset ℕ}
def Half (a R : ℝ) (S : Finset ℕ) := ∀ p ∈ S, H a (p/R) ≠ 0 → R-2*(a*R) < p
set_option maxHeartbeats 5000000 in
lemma half_slab (ha : Band a) (hR : 0 < R) (hS : Half a R S)
    (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (hz : ∀ x, H a x = 0 → f x = 0)
    (g : ℝ → ℝ)
    (hg : ∀ t : ℝ, R-2*(a*R) ≤ t → t ≤ R-a*R → f (t/R)*(3*(a*R)^2) = g t) :
    (∑ p ∈ S, f (p/R)*thetaWeight 1 p)*(3*(a*R)^2) ≤
      ∑ p ∈ Ioc ⌊R-2*(a*R)⌋₊ ⌊R-a*R⌋₊, g p * thetaWeight 1 p := by
  let V := R-2*(a*R)
  let W := R-a*R
  have ha' := ha.pos
  have hv : 0 ≤ V := by
    unfold V
    linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le,hR]
  have hw : 0 ≤ W := by
    unfold W
    linarith only [mul_le_mul_of_nonneg_right ha.hi hR.le,hR]
  let F := fun p : ℕ => f (p/R)*thetaWeight 1 p * (3*(a*R)^2)
  have hf' (p : ℕ) : 0 ≤ F p := mul_nonneg (mul_nonneg (hf _) (theta_nonneg _)) (by positivity)
  let T := S.filter fun p : ℕ => H a (p/R) ≠ 0
  have he : ∑ p ∈ S, F p = ∑ p ∈ T, F p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp h
    have hh : H a (p/R) = 0 := by
      by_contra hn
      exact h (mem_filter.mpr ⟨hp,hn⟩)
    simp [F,hz _ hh]
  rw [sum_mul]
  change ∑ p ∈ S, F p ≤ _
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (t:=Ioc ⌊V⌋₊ ⌊W⌋₊) ?_
    (fun p _ _ => hf' p)).trans_eq ?_
  · intro p hp
    obtain ⟨hp,hs⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hv).mpr (hS p hp hs),
      Nat.le_floor (first_nonzero ha hR hs).2.le⟩
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
    unfold F
    rw [mul_right_comm,hg _ ((Nat.floor_lt hv).mp hl).le
      ((Nat.cast_le.mpr hr).trans (Nat.floor_le hw))]
end
section
variable {a b d k E : ℝ} {N : ℕ}
def T2 (u E : ℝ) := ∀ {v : ℝ}, u ≤ v → ∀ s : Finset ℕ,
    (∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) →
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u)+E
def cut (S : Finset ℕ) (b d : ℝ) := S.filter (fun p : ℕ => log p ≤ b-d)
def full (a : ℝ) := 1.00012 + 0.833764/(2*a)
lemma large_nat (hL : 108 ≤ log N) : 100000 ≤ N := by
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
lemma log_posE (hE : 0 ≤ E) (ha : 36 ≤ a) (hab : a ≤ b) : 0 ≤ log (b/a)+E := by
  have hx : 1 ≤ b/a := (one_le_div (by linarith : 0 < a)).mpr hab
  exact add_nonneg (log_nonneg hx) hE
lemma full_lower (ha : 36 ≤ a) (hu : a ≤ 60) : 1.007 ≤ full a := by
  have : 0 < a := by linarith
  unfold full
  rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith
end
section
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
variable {a u R d x : ℝ} {N q r s : ℕ} {S : Finset ℕ}
lemma ratio_log (hn : 0 < N) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hx : B (log N) q-u-d < log r) (h : u < log s) :
    -d < log ((s:ℝ)/scale N q r) := by
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  rw [log_div (by positivity) (scale_pos hn hq hr).ne',scale,log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  unfold B at hx
  linarith only [hx,h]
end
section
variable {R u b : ℝ}
set_option maxHeartbeats 5000000 in
theorem far_price (hθ : Theta u) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp u ≤ R) :
    ∑ p ∈ Ioc ⌊R-1.5*b⌋₊ ⌊R-b⌋₊, poly R b 1 p * thetaWeight 1 p ≤
      1/6*b^3 + 0.00003*b^2*R := by
  have he := room hR
  have h := poly_price (X:=R) (b:=b) (y:=R-1.5*b) (w:=R-b) hθ R b 1
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  have hl := (hθ (R-1.5*b) (by linarith)).1
  refine h.trans ?_
  unfold poly area
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg b),
    pow_nonneg hb.le 3,mul_nonneg (sq_nonneg b) ((exp_pos _).le.trans hR)]
set_option maxHeartbeats 5000000 in
theorem farJ_price (hθ : Theta u) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp u ≤ R) :
    ∑ p ∈ Ioc ⌊R-1.5*b⌋₊ ⌊R-b⌋₊,
      poly (R-808/1098*b) (b-808/1098*b) 1.098 p * thetaWeight 1 p ≤
      0.082*b^3 + 0.00003*b^2*R := by
  have he := room hR
  have h := poly_price (X:=R) (b:=b) (y:=R-1.5*b) (w:=R-b) hθ
      (R-808/1098*b) (b-808/1098*b) 1.098
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  have hl := (hθ (R-1.5*b) (by linarith)).1
  refine h.trans ?_
  unfold poly area
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg b),
    pow_nonneg hb.le 3,mul_nonneg (sq_nonneg b) ((exp_pos _).le.trans hR)]
set_option maxHeartbeats 5000000 in
theorem mid_price (hθ : Theta u) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp u ≤ R) :
    ∑ p ∈ Ioc ⌊R-2.5*b⌋₊ ⌊R-2*b⌋₊, poly R (3*b) (-1) p * thetaWeight 1 p ≤
      5/6*b^3 + 0.00006*b^2*R := by
  have he := room hR
  have h := poly_price (X:=R) (b:=b) (y:=R-2.5*b) (w:=R-2*b) hθ R (3*b) (-1)
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  have hl := (hθ (R-2.5*b) (by linarith)).1
  have hr := (hθ (R-2*b) (by linarith)).2
  refine h.trans ?_
  unfold poly area
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg b),mul_le_mul_of_nonneg_left hr (sq_nonneg b),
    pow_nonneg hb.le 3,mul_nonneg (sq_nonneg b) ((exp_pos _).le.trans hR)]
set_option maxHeartbeats 5000000 in
theorem midJ_price (hθ : Theta u) (hb : 0 < b) (hc : b ≤ R/4) (hR : exp u ≤ R) :
    ∑ p ∈ Ioc ⌊R-2.5*b⌋₊ ⌊R-2*b⌋₊,
      poly (R-4158/2773*b) (3*b-4158/2773*b) (-2.773) p * thetaWeight 1 p ≤
      0.752*b^3 + 0.00007*b^2*R := by
  have he := room hR
  have h := poly_price (X:=R) (b:=2*b) (y:=R-2.5*b) (w:=R-2*b) hθ
      (R-4158/2773*b) (3*b-4158/2773*b) (-2.773)
      (by linarith) (by linarith) (by linarith) (by
        intro t ht
        unfold slope
        exact abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2,hb]))
  have hl := (hθ (R-2.5*b) (by linarith)).1
  have hr := (hθ (R-2*b) (by linarith)).2
  refine h.trans ?_
  unfold poly area
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg b),mul_le_mul_of_nonneg_left hr (sq_nonneg b),
    pow_nonneg hb.le 3,mul_nonneg (sq_nonneg b) ((exp_pos _).le.trans hR)]
end
section
variable {u R a y w : ℝ} {S : Finset ℕ}
def Slice (a R y w : ℝ) (S : Finset ℕ) :=
  ∀ p ∈ S, H a (p/R) ≠ 0 → y < p ∧ (p:ℝ) ≤ w
set_option maxHeartbeats 5000000 in
lemma sample_interval (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hS : Slice a R y w S)
    (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (hz : ∀ x, H a x = 0 → f x = 0)
    (g : ℝ → ℝ) (hg : ∀ t : ℝ, y ≤ t → t ≤ w → f (t/R)*(3*(a*R)^2) = g t) :
    (∑ p ∈ S, f (p/R)*thetaWeight 1 p)*(3*(a*R)^2) ≤
      ∑ p ∈ Ioc ⌊y⌋₊ ⌊w⌋₊, g p * thetaWeight 1 p := by
  let F := fun p : ℕ => f (p/R)*thetaWeight 1 p * (3*(a*R)^2)
  have hf' (p : ℕ) : 0 ≤ F p := mul_nonneg (mul_nonneg (hf _) (theta_nonneg _)) (by positivity)
  let T := S.filter fun p : ℕ => H a (p/R) ≠ 0
  have he : ∑ p ∈ S, F p = ∑ p ∈ T, F p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp h
    have hh : H a (p/R) = 0 := by
      by_contra hn
      exact h (mem_filter.mpr ⟨hp,hn⟩)
    simp [F,hz _ hh]
  rw [sum_mul]
  change ∑ p ∈ S, F p ≤ _
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg (t:=Ioc ⌊y⌋₊ ⌊w⌋₊) ?_
    (fun p _ _ => hf' p)).trans_eq ?_
  · intro p hp
    obtain ⟨hp,hs⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hy).mpr (hS p hp hs).1,Nat.le_floor (hS p hp hs).2⟩
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hp
    unfold F
    rw [mul_right_comm,hg _ ((Nat.floor_lt hy).mp hl).le
      ((Nat.cast_le.mpr hr).trans (Nat.floor_le hw))]
set_option maxHeartbeats 5000000 in
theorem mid_sum (hθ : Theta u) (ha : Band a) (hu : 36 ≤ u) (hR : 0 < R)
    (hS : Slice a R (R-2.5*(a*R)) (R-2*(a*R)) S) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test u a R p) ≤ 0.4221/6*R := by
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
theorem far_sum (hθ : Theta u) (ha : Band a) (hu : 36 ≤ u) (hR : 0 < R)
    (hS : Slice a R (R-1.5*(a*R)) (R-a*R) S) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test u a R p) ≤ 0.084/6*R := by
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
theorem half_sum_sharp (hθ : Theta u) (ha : Band a) (hu : 36 ≤ u) (hR : 0 < R)
    (hS : Half a R S) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test u a R p) ≤ 0.4204/6*R := by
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
theorem three_quarter_sum (hθ : Theta u) (ha : Band a) (hu : 36 ≤ u) (hR : 0 < R)
    (hc : ∀ p ∈ S, H a (p/R) ≠ 0 → R-2.5*(a*R) < p) (hs : ∀ p ∈ S, exp u < (p:ℝ)) :
    (∑ p ∈ S, test u a R p) ≤ 0.8425/6*R := by
  let Z := fun p : ℕ => (p:ℝ) ≤ R-2*(a*R)
  have hm : Slice a R (R-2.5*(a*R)) (R-2*(a*R)) (S.filter Z) := by
    intro p hp hz
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    exact ⟨hc p hp hz,ht⟩
  have hn : Half a R (S.filter (fun p => ¬Z p)) :=
    fun _ h _ => not_le.mp (mem_filter.mp h).2
  rw [←sum_filter_add_sum_filter_not S Z]
  exact (add_le_add (mid_sum hθ ha hu hR hm (fun p h => hs p (mem_filter.mp h).1))
    (half_sum_sharp hθ ha hu hR hn (fun p h => hs p (mem_filter.mp h).1))).trans_eq (by ring)
end
end Late.Core.Chord
end ChenTent
namespace SignedReflection.Reciprocal.S09.Adjust
namespace SharpExtend195
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨195,200,32,3201,2135456823311508,6305039478318696,7488,256,5328730941332315,2836347363⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP setup).verified false = true := by decide +kernel
def p := job (zP setup) false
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
def p384:CPX p:=by
 have h:=prep p320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p416:CPX p:=by
 have h:=prep p384 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p417:CPX p:=by
 have h:=prep p416 1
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
def q640:CPX q:=by
 have h:=prep q576 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q704:CPX q:=by
 have h:=prep q640 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q768:CPX q:=by
 have h:=prep q704 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q797:CPX q:=by
 have h:=prep q768 29
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 15 24960 0x3003b203003b002803ae03003ac03003aa02803a90280ba702803a502003a402803a202003a1028039f018039e018039d018039d
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 570 950 true block0 :=
  restart p384.ok q768.ok (by decide +kernel)
def block1:=openRows 2 25528 0x1803b603003b4
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 570 950 true block1 :=
  restart p416.ok q768.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 570 950 true table = true :=
  (b0.join b1).entire p417.ok q797.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end SharpExtend195
namespace SharpExtend190
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨190,195,32,3121,2135456823311508,6305039478318696,7296,256,5328730941332315,4126861060⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP setup).verified false = true := by decide +kernel
def p := job (zP setup) false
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
def p384:CPX p:=by
 have h:=prep p320 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p403:CPX p:=by
 have h:=prep p384 19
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
def q640:CPX q:=by
 have h:=prep q576 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q704:CPX q:=by
 have h:=prep q640 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q736:CPX q:=by
 have h:=prep q704 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q768:CPX q:=by
 have h:=prep q736 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q771:CPX q:=by
 have h:=prep q768 3
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 29 24320 0x200b970180396020039501803940180393018039201803910180390018038f018038e010038d018038c010038c0100b8b010038a010038a0100b89010038800803880180387010038600803860100385008038501003840080384010038300803830080383
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 556 924 true block0 :=
  restart p384.ok q736.ok (by decide +kernel)
def block1:=openRows 4 24848 0x18039c018039b020039a0200399
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 556 924 true block1 :=
  restart p384.ok q768.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 556 924 true table = true :=
  (b0.join b1).entire p403.ok q771.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end SharpExtend190
end SignedReflection.Reciprocal.S09.Adjust
end
