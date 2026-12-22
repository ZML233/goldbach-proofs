import Conjectures.Goldbach.ZwsAllSpectral.High102P02

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace ChenTent.Late.Near
open ChenTent.Medium (unit)
open ChenTent.Near (grid cost_near)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
set_option maxHeartbeats 5000000 in
theorem per_prime (g : GRH) (hn : 0 < N) (hL : 180 ≤ log N)
    (hq : q.Prime) (_hz : 0.089*log N < log q) (hl : log q ≤ log N/3) (d : Cell)
    (hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p) :
    log N / 4 * longMass d N q ≤
      ((N:ℝ)/6 * (1.0117/2)) * unit (log N) q := by
  have hb : 0 < B (log N) q := by unfold B; linarith
  have hs₀ : ∀ p ∈ d.long, 60 ≤ log p := fun p hp => by
    have hh := (hs p hp).2
    unfold A at hh
    linarith only [hh,hL]
  have he : B (log N) q * longMass d N q ≤
      2 * ∑ r ∈ d.long, ∑ s ∈ d.long, test (alpha N) (scale N q r) s := by
    unfold longMass
    simp only [mul_sum]
    have h := sum_le_sum (s := d.long) fun r hr => sum_le_sum (s := d.long) fun s h =>
      symmetric d (band (large_nat hL)) hn hq hb.le (hs r hr).1 (hs s h).1 (hs₀ r hr) (hs₀ s h)
    simp only [sum_add_distrib] at h
    have ht : (∑ r ∈ d.long, ∑ s ∈ d.long, test (alpha N) (scale N q s) r) =
        ∑ r ∈ d.long, ∑ s ∈ d.long, test (alpha N) (scale N q r) s := sum_comm
    rw [ht,← two_mul] at h
    simpa only [mul_sum] using h
  have hrow := row_bound g hn hL hq hl d.long hs
  have h₁ := he.trans (mul_le_mul_of_nonneg_left hrow (by norm_num))
  apply le_of_mul_le_mul_left _ hb
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ log N / 4 by linarith)
  unfold unit
  unfold A at h₂
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq.pos
  field_simp at h₂ ⊢
  linarith only [h₂]
theorem short_interval (d : Cell) (hb : d.b = log N)
    (hz : 0.089 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y)
    (hq : q ∈ d.short N) :
    Nat.Prime q ∧ 0.089*log N < log q ∧ log q ≤ log N/3 := by
  rw [short,Q] at hq
  obtain ⟨hr,hpr,hz',-⟩ := mem_filter.mp hq
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hpr.pos
  have hu := (log_le_iff_le_exp hq₀).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans
      (Nat.floor_le (exp_pos _).le))
  exact ⟨hpr,hz.trans_lt ((lt_log_iff_exp_lt hq₀).mpr hz'),by linarith only [hu,hb,hy]⟩
set_option maxHeartbeats 5000000 in
theorem cell_main (g : GRH) (hL : 180 ≤ log N) (d : Cell) (hb : d.b = log N)
    (hz : 0.089 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * 0.2845 := by
  have hn : 0 < N := by have := large_nat hL; omega
  have hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p := by
    intro p hp
    obtain ⟨_,hpr,hlo,-⟩ := mem_filter.mp hp
    exact ⟨hpr,hy.trans_lt hlo⟩
  have hy' : log N/3 ≤ d.Y := by linarith only [hy,d.hpos]
  have hshort : ∀ q ∈ d.short N, Nat.Prime q ∧ 0.089*log N < log q ∧ log q ≤ log N/3 :=
    fun _ hq => short_interval d hb hz hy' hq
  have h₁ := (grid g hL (d.short N) hshort).trans cost_near
  have he : d.tL N (fun _ => 1) = ∑ q ∈ d.short N, log N / 4 * longMass d N q := by
    rw [tL_eq,hb,mul_sum]
    simp only [longMass,Nat.cast_mul,mul_one]
  rw [he]
  calc
    _ ≤ ∑ q ∈ d.short N, ((N:ℝ)/6 * (1.0117/2)) * unit (log N) q :=
      sum_le_sum fun q hq => per_prime g hn hL (hshort q hq).1
        (hshort q hq).2.1 (hshort q hq).2.2 d hs
    _ ≤ _ := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) N),
        Nat.cast_nonneg (α := ℝ) N]
end ChenTent.Late.Near
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
section
open SpectralChen.Intervals.Rows (B B_pos V V_pos tripleWeight)
open SpectralChen.Intervals.Rows.Quadratic (starred)
open Real SignedStep
variable {N q k : ℕ} {P : List ℕ} {z key t w : ℝ} {U : Bounds}
namespace MidInput
variable {c : Cell} {C M a ξ : ℝ} (h : MidInput c N P C M)
include h
set_option maxHeartbeats 5000000 in
theorem near_triple_bound (hn : 4 ≤ N) (hL : 180 ≤ log N)
    (hl : log N ≤ c.b) (hx : ξ ≤ 0.2 * log N)
    (hcover : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hc : Covers (tReflectedSample c N P key C) (M/0.2814) t w [] (P++seven) U)
    (hk : k*w ≤ t) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      C*v (P ++ seven)*M*(1+(U k).1)/V N c.z := by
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
  apply (div_le_div_of_nonneg_right (c.tTest hn hl hD hpos ht) (B_pos hn _ _).le).trans
  apply le_trans _ (div_le_div_of_nonneg_right hmain hv.le)
  change c.tL N F / B .first N c.z ≤ c.tL N F / ((N:ℝ)/6) / V N c.z
  rw [B]
  exact le_of_eq (by ring)
end MidInput
end
section
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset
variable {c : Cell} {N d : ℕ} {H S G m y M t : ℝ}
open SpectralChen.Intervals SmoothingLimit
set_option maxHeartbeats 5000000 in
theorem near_kernel_T9 (hL : 180 ≤ log N) (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : N.Coprime d)
    (ht : c.T5 d 0.5 0.60) (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ H/2) :
    |c.tL N (Cell.residue N d) - c.tL N (Cell.reference d)| / ((N:ℝ)/6) ≤
      midKernel c N H S d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  have hm := c.tT8_T9_four (ChenTent.Late.band (ChenTent.Late.Near.large_nat hL)) hn hz hD hY hd hc (by norm_num) (by norm_num) ht
  have hmo : Moment.price (0.60+0.5*log d) 0.5 ≤ moment H := by
    have he : 0.60+0.5*log d ≤ 0.60+0.5*(H/2) := by linarith
    have hh := pow_le_pow_left₀ (by linarith only [log_natCast_nonneg d]) he 2
    unfold moment Moment.price
    linarith
  have hcost : c.cost N d ≤ √S + √(2*exp (c.b-2*c.Y)/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right (c.spacing_finite N)
      (by positivity : (0:ℝ) ≤ d))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * √S * √(2*exp (c.b-2*c.Y)/d) by positivity]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  trans 4 * ((3*c.b/(2*√(N:ℝ))) * Moment.price (0.60+0.5*log d) 0.5 * c.cost N d)
  · apply le_of_eq
    have hs' := sqrt_pos.mpr hN
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have h₁ : 0 ≤ c.cost N d := Real.sqrt_nonneg _
  have h₂ : 0 ≤ Moment.price (0.60+0.5*log d) 0.5 := by
    have := log_natCast_nonneg d
    unfold Moment.price
    positivity
  have h₃ := moment_nonneg hH'.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)) hmo h₂ (by positivity))
    hcost h₁ (by positivity)
end
section
open SpectralChen.Intervals SmoothingLimit
open Real Finset SignedStep
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {ξ t H S G m M w C key : ℝ}
namespace MidInput
variable (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G m M)
include h r
set_option maxHeartbeats 5000000 in
theorem near_product_cost (hL : 180 ≤ log N) (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ t) :
    ProductBound N (tReflection c N - tReflectedRef c N P) (A ++ I) (midKernel c N H S) := by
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
  exact near_kernel_T9 hL h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc (r.long _) r.short r.height hb
set_option maxHeartbeats 5000000 in
theorem near_update (hL : 180 ≤ log N) (hM : 4*m ≤ M) {U : Bounds} (he : P ++ seven = J ++ I)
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
      1.00001 * 2 ^ I.length / v I * (d * midKernel c N H S d / M) ≤
        Min.min (V k).1 (V k).2 := by
    intro d hd k _ hk
    simp only [V,min_self]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mid_payment (S:=S) h.positive hd hH r.time r.positive hM r.gap hk)
      (by positivity : 0 ≤ 2^I.length / v I))
    exact le_of_eq (by ring)
  have hh := h.price (B:=V) (key:=key) r.length (fun _ => h.near_product_cost r hL he)
    (mid_kernel_cost _ _ _ hH) he hp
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
theorem near_reflected_head {c : Cell} {N : ℕ} {P : List ℕ} {ξ S G m M C key : ℝ}
    (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G m M)
    (hL : 180 ≤ log N) (hM : 4*m ≤ M)
    (he : P ++ seven = J ++ I)
    (hh : Head 1.007 w H (13*H) (productPrice w H S G m) I U) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t w J I U := by
  have hcap := h.finite_product_cap (key:=key)
  exact hh.covers hcap.coeff (r.time.trans (by linarith only [r.within,r.height]))
    he hcap.odd hcap.cap_bound (h.product_seed r.height) (fun he hc => h.near_update r hL hM he hc)
end
end SpectralChen.Resolvent.Finite
namespace SignedReflection.Reciprocal.S09.Near
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
structure Scene (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 180 ≤ log N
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
  have ha : 16 ≤ 0.089*log N := by linarith
  have hb : 0.089*log N ≤ log N/3 := by linarith
  have h₁ := SignedReflection.Reciprocal.t2 G (by linarith : 15 ≤ 0.089*log N) hb
    (c.short N) (by
      intro p hp
      obtain ⟨hpr,hz,hu⟩ := ChenTent.Late.Near.short_interval c d.top d.start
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
  linarith only [h₁,h₂,Real.log_two_lt_d9,ChenTent.Near.endpoint ha,
    ChenTent.Near.endpoint (ha.trans hb)]
set_option maxHeartbeats 5000000 in
lemma input (G : GRH) : MidInput c N (P ξ) (S09.scale N c) 0.2845 := by
  have hL := d.large
  have hn : 0 < N := by have := ChenTent.Late.Near.large_nat hL; omega
  have hz : 9.875 ≤ c.Z := by linarith [d.start]
  have hcut : 2 ≤ c.z := cut_big hz
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have hm : c.Z ≤ ξ := by linarith [d.early,d.stop]
  have hw : ξ ≤ c.Y-c.h := by linarith [d.floor,d.late]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => Grid.mem_P_seven hξ
  refine ⟨hn,by linarith,by linarith [d.top],by norm_num,hcut,hm.trans hw,
    by linarith [d.top,d.floor,d.width],P_seven_nodup ξ,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,?_,S09.scale_pos G c hz N,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Grid.v_lower G hξ) (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [d.late,hL]
  · rw [mul_comm]
    exact ChenTent.Late.Near.cell_main G hL c d.top d.start d.floor
  · exact reflected_survival d.top.ge hz (by linarith [d.top,d.width,d.floor,d.start])
      hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
      (fun _ => Grid.mem_P_seven hz)
set_option maxHeartbeats 5000000 in
lemma quote (G : GRH) (e : Entry r z) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.4 ≤ val z.W) (hM : 4*val z.m ≤ 0.2845) :
    PriceInput c N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) (val z.m) 0.2845 := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  apply PriceInput.of_grh G.complete (by linarith) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width _ _ _ _ e.hm (by linarith [e.hm])
  · unfold Cell.lo; linarith [d.floor]
  · unfold Cell.U; linarith [d.top,d.ceil,d.stop]
  · unfold Cell.hi Cell.U Cell.lo; linarith [d.top,d.width,d.floor,d.start]
  · change (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256-c.b+2*c.Y
    linarith only [e.gap,d.top,hu,hy]
end Scene
end
section
def tr (z : OpeningGroup) (k t : ℕ) := fetch (terminal z true (depth z) t).u k
set_option maxHeartbeats 5000000 in
theorem reflected {R : ℕ} (G : GRH) (e : Entry r z)
    (hv : z.valid = true) (hi : z.certificate = true) (hd : z.K ∣ 32)
    (ha : accept z true (depth z) R = true)
    (hle : t ≤ R) (hp : pays (Grid.extra z.K t) = true) (hk : r.k z < z.n)
    (hn : 4 ≤ N) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (d : Scene N c ((t:ℝ)/z.K))
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.4 ≤ val z.W) (hM : 4*val z.m ≤ 0.2845) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      1.001*0.743/0.738*0.2845*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 19 ≤ (t:ℝ)/z.K := by linarith only [d.large,d.early]
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have hz : 9.875 ≤ c.Z := by linarith only [d.large,d.start]
  have h := d.input G
  have p := d.quote G e hl hu hy hS hM
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (S09.scale N c)) (0.2845/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (z.initial true)) :=
    near_reflected_head h p d.large hM (SpectralChen.Lanes.split hx)
      (z.reflected_receipt hv (OpeningGroup.tables hi) (OpeningGroup.head_ok hi true).1)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [e.hi,hu,hl]
  have htrans := SpectralChen.Lanes.transfer (ref := true) G hv hi hd hx (r:=t) rfl ht
    ha hle hp (by norm_num : (0:ℝ) < 0.2845/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.near_triple_bound hn d.large d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  exact h₁.trans (S09.scale_ratio G c hz hξ (by norm_num) (val_nonneg _) N)
end
section
def limitCost (strong : Bool) : ℕ := if strong then 9933200 else 9998000
def paid (D X A Z K T : ℕ) (strong : Bool) : Bool :=
  decide (10000000*(2*D*S+X)*(738*128*T) + 2*1001*743*2845*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(738*128*T))
theorem cost {D X A Z K T : ℕ} {b : Bool} (_hk : 0 < K) (ht : 0 < T)
    (hb : paid D X A Z K T b = true) :
    val D + units X / 2 +
      1.001*0.743/0.738*0.2845*((Z:ℝ)/128)/((T:ℝ)/K)*(1+val A) ≤
      (limitCost b:ℝ)/10000000 := by
  rw [paid, decide_eq_true_eq] at hb
  have hc : (10000000:ℝ)*(2*D*S+X)*(738*128*T) + 2*1001*743*2845*S*Z*K*((S:ℝ)+A)
      ≤ 2*(limitCost b:ℝ)*(S:ℝ)^2*(738*128*T) := by exact_mod_cast hb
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
  have hz : 15 ≤ c.Z := by linarith only [d.start,d.large]
  have hv : 0.738 / c.Z ≤ V N c.z := Product.V_lower ChenTent.lines hz N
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
open SignedReflection.Packets.HalfLine.TFinite
section
abbrev Item := Row × ℕ
def accepts (z : OpeningGroup) (L R : ℕ) :=
  decide (z.K ∣ 32 ∧ 14*S ≤ 10*z.W ∧ 40000*z.m ≤ 2845*S) &&
  z.valid && z.certificate && (zP3 z).verified false &&
  accept (zP3 z) false (depth z) L && accept z true (depth z) R
def shape (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 180*128 ≤ r.lo ∧ 89*r.hi ≤ 1000*r.iz ∧ 100*r.iz ≤ 9*r.lo ∧
      r.hi+6 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 3*r.hi*z.K ≤ 25*128*t ∧ 5*128*t ≤ r.lo*z.K)
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (r.minus (zP3 z)) (r.debit (zP3 z)) (tr z (r.k z) t) r.iz z.K t b
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  chkAux it.1 z && shape z it.1 it.2 L R &&
  pays (Grid.extra z.K (it.1.lower z)) && pays (Grid.extra z.K it.2) &&
  antiCheck z.n (it.1.one (zP3 z)) && receipt z it.1 it.2 b
def reaches (stop : ℕ) : ℕ → List Item → Bool
  | l, [] => decide (stop ≤ l)
  | l, (r,_)::ys => decide (r.lo ≤ l) && reaches stop r.hi ys
def validBook (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  accepts z L R && reaches (128*z.H) (128*z.lo) xs && xs.all (rowCheck z L R b)
set_option maxHeartbeats 5000000 in
lemma reaches_spec {stop l : ℕ} {xs : List Item} {x : ℝ}
    (h : reaches stop l xs = true) (ha : (l:ℝ)/128 ≤ x) (hb : x < (stop:ℝ)/128) :
    ∃ p ∈ xs, p.1.left ≤ x ∧ x ≤ (p.1.hi:ℝ)/128 := by
  induction xs generalizing l with
  | nil =>
    simp only [reaches,decide_eq_true_eq] at h
    exact False.elim (by
      have he : (stop:ℝ) ≤ l := by exact_mod_cast h
      linarith)
  | cons p ps ih =>
    obtain ⟨r,t⟩ := p
    simp only [reaches,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : x ≤ (r.hi:ℝ)/128
    · exact ⟨(r,t),List.mem_cons_self,le_trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) (by norm_num)) ha,e⟩
    obtain ⟨p,hm,hp⟩ := ih h.2 (le_of_not_ge e)
    exact ⟨p,List.mem_cons_of_mem _ hm,hp⟩
end
section
variable {L R i j : ℕ} {x y : Pair} {b : Bool} {xs ys : List Item}
def localRead (z : OpeningGroup) (L R : ℕ) (b : Bool) (r : Row) (t : ℕ) (a d : Pair) :=
  chkAux r z && shape z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t b
def resumeCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (i : ℕ) (x : Pair)
    (j : ℕ) (y : Pair) (xs : List Item) :=
  xs.all fun p =>
    let r := p.1
    let t := p.2
    decide (i ≤ (job (zP3 z) false).len (r.lower z) ∧ j ≤ (job z true).len t) &&
      localRead z L R b r t ((job (zP3 z) false).resume i x (r.lower z))
        ((job z true).resume j y t)
def RowsOK (z : OpeningGroup) (L R : ℕ) (b : Bool) (xs : List Item) :=
  xs.all (rowCheck z L R b) = true
theorem restart (hp : (job (zP3 z) false).Point i x) (hq : (job z true).Point j y)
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
    (hp : (job (zP3 z) false).Point ((job (zP3 z) false).len L) x)
    (hq : (job z true).Point ((job z true).len R) y)
    (hs : decide (z.K ∣ 32 ∧ 14*S ≤ 10*z.W ∧ 40000*z.m ≤ 2845*S) = true)
    (hv : z.valid = true) (hc : z.certificate = true) (hc' : (zP3 z).verified false = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hs,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
end
end SignedReflection.Reciprocal.S09.Near
namespace ChenTent
namespace Short
open Finset Real ArithmeticFunction DirichletCharacter
open SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
open scoped Classical
variable {N X n d f : ℕ}
lemma size (hL : 1000 ≤ Real.log N) : 10^10 ≤ N := by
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
lemma root_size (hx : 10^8 ≤ X) : 10000 ≤ √X :=
  (Real.le_sqrt (by norm_num) (by positivity)).mpr
    ((by norm_num : (10000:ℝ)^2 ≤ 10^8).trans (by exact_mod_cast hx))
set_option maxHeartbeats 5000000 in
lemma high_power (hN : 1 ≤ (N:ℝ)) :
    Chebyshev.psi N - Chebyshev.theta N ≤ 17 * √N := by
  have h (j : ℕ) (hj : 2 ≤ j) :
      Chebyshev.psi ((N:ℝ)^(1 / (j:ℝ))) ≤ (Real.log 4 + 4) * √N := by
    apply (Chebyshev.psi_le_const_mul_self (by positivity)).trans
    rw [Real.sqrt_eq_rpow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hN
      (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hj))
  have h4 : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  linarith only [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (N:ℝ),
    h 2 le_rfl,h 3 (by decide),h 5 (by decide),
    mul_le_mul_of_nonneg_right h4 (sqrt_nonneg (N:ℝ)),sqrt_nonneg (N:ℝ)]
set_option maxHeartbeats 5000000 in
private lemma error_at (hx : 0 < X) (hd : 0 < d) (hdx : d ≤ X)
    (χ : DirichletCharacter ℂ d) (N t : ℕ) :
    ‖(clean N X t : ℂ) * χ t - (raw X t : ℂ) * χ.primitiveCharacter t‖ ≤
      (if 0 < t ∧ ¬t.Prime then 2*vonMangoldt t else 0) +
      (if t ∣ N then 2*vonMangoldt t else 0) := by
  have hpos : 0 ≤ 2 * vonMangoldt t := mul_nonneg (by norm_num) vonMangoldt_nonneg
  have hlo : 0 ≤ (if 0 < t ∧ ¬t.Prime then 2*vonMangoldt t else 0) :=
    ite_nonneg hpos le_rfl
  have hhi : 0 ≤ (if t ∣ N then 2*vonMangoldt t else 0) := ite_nonneg hpos le_rfl
  by_cases ht : tent X t = 0
  · simpa only [clean,raw,ht,mul_zero,ite_self,Complex.ofReal_zero,zero_mul,sub_self,norm_zero]
      using add_nonneg hlo hhi
  obtain ⟨hlt,_⟩ := tent_support hx ht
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
  · rw [ite_eq_left (And.intro (hx.trans hlt) hp)]
    exact he.trans (le_add_of_nonneg_right hhi)
set_option maxHeartbeats 5000000 in
theorem clean_cost (hn : 0 < N) (hx : 0 < X) (hd : 0 < d) (hdx : d ≤ X)
    (χ : DirichletCharacter ℂ d) :
    ‖transform N (clean N X) χ - transform N (raw X) χ.primitiveCharacter‖ ≤
      34 * √N + 2 * Real.log N := by
  have hpow : ∑ t ∈ (range N).filter (fun t => 0<t ∧ ¬t.Prime), vonMangoldt t ≤
      17 * √N := by
    apply le_trans _ (high_power (N:=N) (by exact_mod_cast hn))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro t ht
    obtain ⟨ht,h₁,h₂⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,(mem_range.mp ht).le⟩,h₂⟩
  have hdiv : ∑ t ∈ (range N).filter (fun t => t ∣ N), vonMangoldt t ≤ Real.log N := by
    rw [← vonMangoldt_sum]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro t ht
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ht).2,hn.ne'⟩
  rw [transform,transform,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ => error_at hx hd hdx χ N t)).trans ?_)
  rw [sum_add_distrib,← sum_filter,← sum_filter,← mul_sum,← mul_sum]
  linarith only [hpow,hdiv]
set_option maxHeartbeats 5000000 in
lemma primitive [NeZero f] (hL : 1000 ≤ Real.log N) (hx : 10^8 ≤ X) (hf : (f:ℝ) ≤ √N)
    {a : ℝ} (hs : √X ≤ a*√N) {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖Q X χ - centerTerm X f‖ ≤ 0.1303 * (a*√N) * Real.log N := by
  have hx' : 0 < X := by omega
  have hf0 : (0:ℝ)<f := by exact_mod_cast NeZero.pos f
  have hf' := log_le_log hf0 hf
  rw [log_sqrt (by positivity)] at hf'
  have hc : C f ≤ 0.1302 * Real.log N := by
    unfold C eta delta
    split <;> linarith only [hL,hf']
  have hg : (Real.log f+70)*(X:ℝ)^(-(1/4:ℝ)) ≤ Real.log f+70 :=
    mul_le_of_le_one_right (by linarith only [log_natCast_nonneg f])
      (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hx') (by norm_num))
  apply (lines.quadratic hx' hp).trans
  linarith only [hL,hf',hg,mul_le_mul_of_nonneg_left hc (sqrt_nonneg (X:ℝ)),
    mul_le_mul_of_nonneg_right (root_size hx) (log_natCast_nonneg N),
    mul_le_mul_of_nonneg_right hs (log_natCast_nonneg N)]
set_option maxHeartbeats 5000000 in
lemma raw_bound [NeZero f] (hL : 1000 ≤ Real.log N) (hx : 10^8 ≤ X)
    (hn : 4*X ≤ N) (hf : (f:ℝ) ≤ √N)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖transform N (raw X) χ - center X f‖ ≤ 1.82 * √N * Real.log N := by
  have hx' : 4*(X:ℝ) ≤ N := by exact_mod_cast hn
  have hs₁ : √X ≤ 0.5 * √N := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [hx']
  have hs₂ : √(2*X:ℕ) ≤ 0.708 * √N := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    linarith only [hx',Nat.cast_nonneg (α:=ℝ) N]
  have hs₃ : √(3*X:ℕ) ≤ 0.867 * √N := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    linarith only [hx',Nat.cast_nonneg (α:=ℝ) N]
  have h1 := primitive hL hx hf hs₁ hp
  have h2 := primitive hL (by omega : 10^8 ≤ 2*X) hf hs₂ hp
  have h3 := primitive hL (by omega : 10^8 ≤ 3*X) hf hs₃ hp
  have hnx : 3*X ≤ N := by omega
  rw [raw_transform hnx,center_eq,
    show Q X χ - 8 * Q (2*X) χ + 9 * Q (3*X) χ -
      (centerTerm X f - 8 * centerTerm (2*X) f + 9 * centerTerm (3*X) f) =
      (Q X χ - centerTerm X f) - 8 * (Q (2*X) χ - centerTerm (2*X) f) +
        9 * (Q (3*X) χ - centerTerm (3*X) f) by ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  rw [norm_mul, norm_mul]
  norm_num
  linarith only [h1,h2,h3,mul_nonneg (sqrt_nonneg (N:ℝ)) (log_natCast_nonneg N)]
set_option maxHeartbeats 5000000 in
lemma clean_bound [NeZero d] (hL : 1000 ≤ Real.log N) (hd : (d:ℝ) ≤ √(N/4 : ℕ))
    (χ : DirichletCharacter ℂ d) :
    ‖transform N (clean N (N/4)) χ - center (N/4) χ.conductor‖ ≤
      1.86 * √N * Real.log N := by
  have hn := size hL
  have hx : 10^8 ≤ N/4 := by omega
  have hxn : (1:ℝ) ≤ (↑(N/4 : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N/4 by omega)
  have hdx : d ≤ N/4 := by
    have h : (d:ℝ) ≤ ((N/4:ℕ):ℝ) := hd.trans ((Real.sqrt_le_left (by positivity)).mpr
      (by nlinarith only [hxn]))
    exact_mod_cast h
  have hf : (χ.conductor : ℝ) ≤ √(N/4:ℕ) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) χ.conductor_dvd_level)).trans hd
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 := clean_cost (N:=N) (X:=N/4) (by omega) (by omega) (NeZero.pos _) hdx χ
  have hf' := hf.trans (sqrt_le_sqrt (by exact_mod_cast Nat.div_le_self N 4 :
    ((N/4:ℕ):ℝ) ≤ N))
  have h2 := raw_bound hL hx (by omega : 4*(N/4) ≤ N) hf' χ.primitiveCharacter_isPrimitive
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (transform N (raw (N/4)) χ.primitiveCharacter) _).trans
  linarith only [h1,h2,
    mul_le_mul_of_nonneg_right (root_size (by omega : 10^8 ≤ N)) (log_natCast_nonneg N),
    mul_le_mul_of_nonneg_left hL (sqrt_nonneg (N:ℝ)),log_natCast_nonneg N]
set_option maxHeartbeats 5000000 in
theorem progression (hL : 1000 ≤ Real.log N) (hd : 0 < d) (hc : N.Coprime d)
    (h : (d : ℝ) ≤ √(N/4 : ℕ)) :
    |mass N d - 2 * ((N/4 : ℕ) : ℝ) / d.totient| ≤ 1.86 * √N * Real.log N := by
  have : NeZero d := ⟨hd.ne'⟩
  have ht : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have he : ((((d.totient:ℝ) * mass N d - 2 * ((N/4:ℕ):ℝ) : ℝ)) : ℂ) =
      ∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ *
        (transform N (clean N (N/4)) χ - center (N/4) χ.conductor) := by
    simp only [mass, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, mul_sub, sum_sub_distrib, sum_orthogonal hc, center_sum hc]
  apply (mul_le_mul_iff_left₀ ht).mp
  conv_lhs => rhs; rw [← abs_of_pos ht]
  rw [← abs_mul,sub_mul,div_mul_cancel₀ _ ht.ne',mul_comm _ (d.totient:ℝ),
    ← Real.norm_eq_abs,← Complex.norm_real,he]
  apply (norm_sum_le _ _).trans
  have hu := sum_le_sum (s := univ) (fun χ _ => clean_bound hL h (χ : DirichletCharacter ℂ d))
  rw [sum_const,card_univ,char_card,nsmul_eq_mul,mul_comm (d.totient:ℝ)] at hu
  apply le_trans _ hu
  exact sum_le_sum fun χ _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
end Short
namespace Middle
open Finset Real ArithmeticFunction DirichletCharacter
open SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
open scoped Classical
variable {N X n d f : ℕ}
lemma size (hL : 106 ≤ Real.log N) : 10^10 ≤ N := by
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
lemma root_size (hx : 10^8 ≤ X) : 10000 ≤ √X :=
  (Real.le_sqrt (by norm_num) (by positivity)).mpr
    ((by norm_num : (10000:ℝ)^2 ≤ 10^8).trans (by exact_mod_cast hx))
end Middle
namespace Spectral
section
open Real
section
open SmoothingLimit DirichletPoisson BetaKernel PrimitiveQuadraticBound
open EulerFactorBounds DigammaBounds PoissonMassBound
open scoped Classical
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
private lemma dgamma (t : ℝ) (ht : 0 < t) (hu : t ≤ 3) :
    (Complex.digamma (t : ℂ)).re - log π ≤ 0 := by
  have hπ : t ≤ π := hu.trans (by linarith only [Real.pi_gt_three])
  have hl := (digamma_bounds ht).2
  exact sub_nonpos.mpr ((hl.trans (sub_le_self _ (by positivity))).trans (log_le_log ht hπ))
set_option maxHeartbeats 5000000 in
lemma mass (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive) :
    poisson_mass χ 4.3 ≤ log (q:ℝ)/2 + 0.325 := by
  have ident := poisson_identity hq hp grh (σ := 4.8) (by norm_num)
  rw [show (4.8:ℝ)-1/2 = 4.3 by norm_num,
    eulerprice_logDeriv_completed χ (by norm_num),Complex.add_re] at ident
  have he := (Complex.re_le_norm _).trans
    (eulersharp_norm_logDeriv_le_of_re_ge χ (z:=((4.8:ℝ):ℂ)) (by norm_num))
  have hg : (logDeriv χ.gammaFactor ((4.8:ℝ):ℂ)).re ≤ 0 := by
    have h := GoldbachR581.logDeriv_gammaFactor_eq_digamma (χ:=χ) (z:=((4.8:ℝ):ℂ))
      (GoldbachR581.gammaFactor_ne_zero_of_re_pos χ (by norm_num))
    rw [h,Complex.div_ofNat_re,Complex.add_re,Complex.neg_re,Complex.log_re,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    by_cases hc : χ.Even
    · have ht := dgamma 2.4 (by norm_num) (by norm_num)
      rw [ite_eq_left hc,show (((4.8:ℝ):ℂ)+0)/2 = ((2.4:ℝ):ℂ) by norm_num]
      linarith only [ht]
    · have ht := dgamma 2.9 (by norm_num) (by norm_num)
      rw [ite_eq_right hc,show (((4.8:ℝ):ℂ)+1)/2 = ((2.9:ℝ):ℂ) by norm_num]
      linarith only [ht]
  linarith only [ident,he,hg]
end
section
private lemma cos_upper {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x^2/2 + x^4/24 := by
  let f (t : ℝ) := 1 - t^2/2 + t^4/24 - cos t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    have hs := sin_ge_sub_cube (Set.mem_Ioi.mp ht).le
    simp (disch := fun_prop) [f]
    linarith only [hs]
  have h : f 0 ≤ f x := hmono (by simp) hx hx
  simp [f] at h
  linarith only [h]
private lemma sin_upper {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x^3/6 + x^5/120 := by
  let f (t : ℝ) := t - t^3/6 + t^5/120 - sin t
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    have hs := cos_upper (Set.mem_Ioi.mp ht).le
    simp (disch := fun_prop) [f]
    linarith only [hs]
  have h : f 0 ≤ f x := hmono (by simp) hx hx
  simp [f] at h
  linarith only [h]
private lemma cos_lower {x : ℝ} (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 ≤ cos x := by
  let f (t : ℝ) := cos t - (1 - t^2/2 + t^4/24 - t^6/720)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [interior_Ici] at ht
    have hs := sin_upper (Set.mem_Ioi.mp ht).le
    simp (disch := fun_prop) [f]
    linarith only [hs]
  have h : f 0 ≤ f x := hmono (by simp) hx hx
  simp [f] at h
  linarith only [h]
set_option maxHeartbeats 5000000 in
lemma cos_price (t : ℝ) :
    353*(1-cos (log (3/2)*t)) ≤ 29.03*t^2-0.397*(t^2)^2+0.00218*(t^2)^3 := by
  have hl : 0.4054 ≤ log (3/2) := by
    rw [log_div (by norm_num) (by norm_num)]
    linarith only [log_three_gt_d9,log_two_lt_d9]
  have hu : log (3/2) ≤ 0.4055 := by
    rw [log_div (by norm_num) (by norm_num)]
    linarith only [log_three_lt_d9,log_two_gt_d9]
  have hp : 0 ≤ log (3/2) := by linarith only [hl]
  have ht := cos_lower (abs_nonneg (log (3/2)*t))
  rw [cos_abs,even_two.pow_abs,show (4:ℕ) = 2*2 from rfl,
    pow_mul,even_two.pow_abs,show (6:ℕ) = 2*3 from rfl,pow_mul,even_two.pow_abs] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hu 2) (sq_nonneg t),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 4) (by positivity : 0 ≤ t^4),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hu 6) (by positivity : 0 ≤ t^6),
    sq_nonneg t,sq_nonneg (t^2),sq_nonneg (t^3)]
set_option maxHeartbeats 5000000 in
lemma numerator_poly (x : ℝ) (_hl : 0 ≤ x) (hu : x ≤ 44) :
    (18.4 + 29.03*x - 0.397*x^2 + 0.00218*x^3)*(x+18.49)^2 ≤
      (36.9*(x+3.75) - (x+18.49))^2 := by
  rcases le_total x 13 with h|h
  · linarith only [sq_nonneg (x-7.51),_hl,sq_nonneg x,
      mul_nonneg (sub_nonneg.mpr h) (sq_nonneg x),sq_nonneg (x^2),
      mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (x^2))]
  · let y := x - 13
    have hy : 0 ≤ y := sub_nonneg.mpr h
    have hv : y ≤ 31 := by unfold y; linarith only [hu]
    have he : x = y+13 := by unfold y; ring
    rw [he]
    linarith only [sq_nonneg (y*(y-11.64)),hy,sq_nonneg y,pow_nonneg hy 3,
      sq_nonneg (y^2),mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (y^2))]
end
section
lemma power_norm {s : ℂ} (hs : s.re = 1/2) {u : ℝ} (hu : 0 < u) :
    ‖(u:ℂ)^s‖ = √u := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu,hs,Real.sqrt_eq_rpow]
lemma power_re {s : ℂ} (hs : s.re = 1/2) {u : ℝ} (hu : 0 < u) :
    ((u:ℂ)^s).re = √u * cos (log u * s.im) := by
  have hn := power_norm hs hu
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu.ne'),←Complex.ofReal_log hu.le] at hn ⊢
  rw [Complex.exp_re,←Complex.norm_exp,hn,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]
def phase (s : ℂ) := √2 * ‖9*(((3/2:ℝ):ℂ)^s)-8‖
lemma phase_sq {s : ℂ} (hs : s.re = 1/2) :
    (phase s)^2 = 371 - 288*√(3/2)*cos (log (3/2)*s.im) := by
  let u := (((3/2:ℝ):ℂ)^s)
  have hn : ‖u‖^2 = 3/2 := by
    rw [show ‖u‖ = √(3/2) from power_norm hs (by norm_num),sq_sqrt (by norm_num)]
  have hr : u.re = √(3/2)*cos (log (3/2)*s.im) := power_re hs (by norm_num)
  have he : ‖9*u-8‖^2 = 81*‖u‖^2 - 144*u.re + 64 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    norm_num [Complex.mul_re,Complex.mul_im]
    ring
  change (√2 * ‖9*u-8‖)^2 = _
  rw [mul_pow,sq_sqrt (by norm_num),he,hn,hr]
  ring
set_option maxHeartbeats 5000000 in
lemma phase_bound {s : ℂ} (hs : s.re = 1/2) :
    (1+phase s)*(s.im^2+18.49) ≤ 36.9*(s.im^2+3.75) := by
  let T := s.im^2
  have ht : 0 ≤ T := sq_nonneg _
  have hl : 352.6 ≤ 288*√(3/2) := by
    have h : 1.2245 ≤ √(3/2) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [h]
  have hu : 288*√(3/2) ≤ 353 := by
    have h : √(3/2) ≤ 1.225 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
    linarith only [h]
  have hm := phase_sq hs
  rcases le_total T 44 with h|h
  · have hp : (phase s)^2 ≤ 18.4 + 29.03*T - 0.397*T^2 + 0.00218*T^3 := by
      unfold T
      linarith only [hm,hl,cos_price s.im,
        mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (cos_le_one (log (3/2)*s.im)))]
    have hw : phase s*(T+18.49) ≤ 36.9*(T+3.75)-(T+18.49) := by
      apply le_of_sq_le_sq _ (by linarith only [ht])
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans (numerator_poly T ht h)
    unfold T at hw
    linarith only [hw]
  · have hp : phase s ≤ 27 := by
      apply le_of_sq_le_sq _ (by norm_num)
      linarith only [hm,hu,mul_le_mul_of_nonneg_left (neg_one_le_cos (log (3/2)*s.im))
        (by positivity : 0 ≤ 288*√(3/2))]
    change (1+phase s)*(T+18.49) ≤ 36.9*(T+3.75)
    linarith only [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ T+18.49),h]
lemma phase_norm {s : ℂ} (hs : s.re = 1/2) :
    ‖1 - 8 * (2:ℂ)^s + 9 * (3:ℂ)^s‖ ≤ 1 + phase s := by
  have he : (3:ℂ)^s = (2:ℂ)^s * ((3/2:ℝ):ℂ)^s := by
    have hp := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (by norm_num : (0:ℝ) ≤ 3/2) s
    norm_num at hp ⊢
    exact hp
  have ht : ‖(2:ℂ)^s‖ = √2 := by simpa using power_norm hs (by norm_num : (0:ℝ) < 2)
  rw [he,show 1 - 8 * (2:ℂ)^s + 9 * ((2:ℂ)^s * ((3/2:ℝ):ℂ)^s) =
      1 + (2:ℂ)^s * (9 * ((3/2:ℝ):ℂ)^s - 8) by ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_one,norm_mul,ht]; rfl)
end
section
open SmoothingLimit BetaKernel PrimitiveQuadraticBound
private theorem lap (x : ℝ) (s : ℂ) (hx : 0 < x) (hs : s.re = 1/2) :
    smoothlimit_laplace (W x) s =
      ((x:ℂ)^s - (auxA x:ℂ)*((4:ℂ)/3)^s - (auxB x:ℂ)*(2:ℂ)^s) / ((s+1)*(s+2)) :=
  betalap_window_laplace x s hx (by linarith only [hs])
set_option maxHeartbeats 5000000 in
lemma tent_laplace (x : ℝ) (s : ℂ) (hx : 0 < x) (hs : s.re = 1/2) :
    smoothlimit_laplace (W x) s - 8*smoothlimit_laplace (W (2*x)) s +
      9*smoothlimit_laplace (W (3*x)) s =
    (x:ℂ)^s * (1 - 8 * (2:ℂ)^s + 9 * (3:ℂ)^s) / ((s+1)*(s+2)) := by
  have hA : (auxA x:ℂ) - 8*(auxA (2*x):ℂ) + 9*(auxA (3*x):ℂ) = 0 := by
    unfold auxA
    push_cast
    field_simp
    ring
  have hB : (auxB x:ℂ) - 8*(auxB (2*x):ℂ) + 9*(auxB (3*x):ℂ) = 0 := by
    unfold auxB
    push_cast
    field_simp
    ring
  have hm (r : ℝ) (hr : 0 ≤ r) :
      (↑(r*x):ℂ)^s = (r:ℂ)^s*(x:ℂ)^s := by
    rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hr hx.le]
  rw [lap x s hx hs,lap (2*x) s (by positivity) hs,lap (3*x) s (by positivity) hs,
    hm 2 (by norm_num),hm 3 (by norm_num),←mul_div_assoc,←mul_div_assoc,←sub_div,←add_div]
  rw [Complex.ofReal_ofNat,Complex.ofReal_ofNat]
  congr 1
  linear_combination -((4:ℂ)/3)^s * hA - (2:ℂ)^s * hB
lemma denominator_bound {s : ℂ} (hs : s.re = 1/2) :
    s.im^2 + 3.75 ≤ ‖(s+1)*(s+2)‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [norm_mul,mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  norm_num [hs]
  linarith only [sq_nonneg s.im]
set_option maxHeartbeats 5000000 in
lemma transform_price {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : s.re = 1/2) :
    ‖smoothlimit_laplace (W x) s - 8*smoothlimit_laplace (W (2*x)) s +
      9*smoothlimit_laplace (W (3*x)) s‖ ≤
      (36.9*√x)/(4.3^2+s.im^2) := by
  have hd := denominator_bound hs
  have hd' : 0 < ‖(s+1)*(s+2)‖ := lt_of_lt_of_le (by positivity) hd
  rw [tent_laplace x s hx hs,norm_div,norm_mul,power_norm hs hx,
    div_le_div_iff₀ hd' (by positivity)]
  have hw := mul_le_mul_of_nonneg_right (phase_norm hs) (by positivity : 0 ≤ s.im^2+18.49)
  linarith only [mul_le_mul_of_nonneg_left (hw.trans (phase_bound hs)) (sqrt_nonneg x),
    mul_le_mul_of_nonneg_left hd (sqrt_nonneg x)]
end
section
open SmoothingLimit DirichletPoisson BetaKernel PrimitiveQuadraticBound
open EulerFactorBounds DigammaBounds PoissonMassBound
open scoped Classical
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
open Set MeasureTheory
def crit (χ : DirichletCharacter ℂ q) (x : ℝ) :=
  GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (W x))
def combo (χ : DirichletCharacter ℂ q) (x : ℝ) (s : ℂ) :=
  crit χ x s - 8*crit χ (2*x) s + 9*crit χ (3*x) s
set_option maxHeartbeats 5000000 in
lemma priced (grh : smoothlimit_grh) (hp : χ.IsPrimitive) {X : ℝ} (hx : 2 ≤ X) :
    Summable (fun z : ℂ => ‖combo χ X z‖) ∧
      (∑' z : ℂ, ‖combo χ X z‖) ≤ (36.9*√X)*(1/4.3)*poisson_mass χ 4.3 := by
  let B := 36.9*√X
  let a : ℝ := 4.3
  have ha : 0<a := by norm_num [a]
  have hpX : 0<X := by linarith
  have hB : 0<B := by unfold B; positivity
  let S := {s : ℂ | 0<s.re ∧ s.re<1 ∧ χ.LFunction s = 0}
  let G := fun z : ℂ => (analyticOrderNatAt χ.LFunction z : ℝ)*(B/(a^2+z.im^2))
  let F := combo χ X
  have hg : Summable (S.indicator G) :=
    (summable_subtype_iff_indicator (s := S)).mp (poisson_zero_envelope hp ha hB)
  have hle (z : ℂ) : ‖F z‖ ≤ S.indicator G z := by
    unfold F combo crit
    rw [←smoothlimit_gm_term_eq,←smoothlimit_gm_term_eq,←smoothlimit_gm_term_eq]
    rw [show smoothlimit_gm_multiplicity χ z * smoothlimit_laplace (W X) z -
        8 * (smoothlimit_gm_multiplicity χ z * smoothlimit_laplace (W (2*X)) z) +
        9 * (smoothlimit_gm_multiplicity χ z * smoothlimit_laplace (W (3*X)) z) =
        smoothlimit_gm_multiplicity χ z * (smoothlimit_laplace (W X) z -
        8 * smoothlimit_laplace (W (2*X)) z + 9 * smoothlimit_laplace (W (3*X)) z) by ring]
    by_cases h : z ∈ S
    · have hz : 0<z.re ∧ z.re<1 ∧ χ.LFunction z=0 := h
      rw [indicator_of_mem h, smoothlimit_gm_multiplicity, ite_eq_left hz, norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (transform_price hpX (smoothlimit_gm_line grh hp hz))
        (Nat.cast_nonneg _)
    · have hz : ¬(0<z.re ∧ z.re<1 ∧ χ.LFunction z=0) := h
      simp [indicator_of_notMem h,smoothlimit_gm_multiplicity,hz]
  have hf : Summable (fun z : ℂ => ‖F z‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg
  refine ⟨hf, (hf.tsum_le_tsum hle hg).trans_eq ?_⟩
  rw [←tsum_subtype S G]
  unfold poisson_mass
  rw [←tsum_mul_left]
  congr 1
  funext z
  dsimp only [G,B,a]
  ring
def trv (χ : DirichletCharacter ℂ q) (x : ℝ) :=
  ∑' j, smoothlimit_laplace (W x) (GoldbachR581.dirichletTrivialZero χ j)
set_option maxHeartbeats 5000000 in
lemma individual (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive)
    {x : ℝ} (hx : 2 ≤ x) :
    psiReal χ x = -trv χ x - ∑' z, crit χ x z ∧
    Summable (crit χ x) ∧ ‖trv χ x‖ ≤ 2 := by
  have hh := critical_bound grh hp hx
  have hpsi := smoothlimit_gm_continuous_formula grh hp (Complex.continuous_ofReal.comp
    (betalap_window_continuous x)) (Real.log_pos (by norm_num : (1:ℝ)<4/3))
    (BetaWindow.support hx) hh.1
  change smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (W x) = _ at hpsi
  rw [real_sum χ hx, ite_eq_right hq,zero_sub] at hpsi
  refine ⟨hpsi,hh.1.of_norm, (trivsharp χ hx).2.2.trans ?_⟩
  have hx' : 0 < x := by linarith only [hx]
  rw [←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [hx]
set_option maxHeartbeats 5000000 in
theorem tent_psi (grh : smoothlimit_grh) (hq : q ≠ 1) (hp : χ.IsPrimitive) {x : ℝ} (hx : 2 ≤ x) :
    ‖psiReal χ x - 8*psiReal χ (2*x) + 9*psiReal χ (3*x)‖ ≤
      36 + 36.9*√x*(1/4.3)*(log q/2+0.325) := by
  obtain ⟨h₁,s₁,t₁⟩ := individual grh hq hp hx
  obtain ⟨h₂,s₂,t₂⟩ := individual grh hq hp (by linarith only [hx] : 2 ≤ 2*x)
  obtain ⟨h₃,s₃,t₃⟩ := individual grh hq hp (by linarith only [hx] : 2 ≤ 3*x)
  have hsum : (∑' z, combo χ x z) =
      (∑' z, crit χ x z) - 8*(∑' z, crit χ (2*x) z) + 9*(∑' z, crit χ (3*x) z) := by
    unfold combo
    rw [(s₁.sub (s₂.mul_left 8)).tsum_add (s₃.mul_left 9),s₁.tsum_sub (s₂.mul_left 8),
      tsum_mul_left,tsum_mul_left]
  have he : psiReal χ x - 8*psiReal χ (2*x) + 9*psiReal χ (3*x) =
      (-trv χ x + 8*trv χ (2*x) - 9*trv χ (3*x)) - (∑' z, combo χ x z) := by
    rw [hsum,h₁,h₂,h₃]
    ring
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_add_le _ _) le_rfl).trans
    rw [norm_neg,norm_mul,norm_mul]
    norm_num
    linarith only [t₁,t₂,t₃]
  · have hh := priced grh hp hx
    exact ((norm_tsum_le_tsum_norm hh.1).trans hh.2).trans
      (mul_le_mul_of_nonneg_left (mass grh hq hp) (by positivity))
end
end
section
open Finset Real ArithmeticFunction DirichletCharacter
open SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
open scoped Classical
variable {N X n d f : ℕ}
set_option maxHeartbeats 5000000 in
lemma high_power (hL : 106 ≤ Real.log N) (hN : 1 ≤ (N:ℝ)) :
    Chebyshev.psi N - Chebyshev.theta N ≤ 1.8 * √N := by
  have h4 : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  have h₂ : Chebyshev.psi ((N:ℝ)^(1/(↑(2:ℕ):ℝ))) ≤ 1.6*√N := by
    rw [Nat.cast_ofNat,←Real.sqrt_eq_rpow]
    have ha := Middle.root_size (by have := Middle.size hL; omega : 10^8 ≤ N)
    have hb : 100 ≤ √(√N) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [ha])
    have hc := log_le_sub_one_of_pos (show 0 < √(√N)/64 by positivity)
    rw [log_div (by positivity) (by norm_num),log_sqrt (by positivity)] at hc
    have hd : Real.log 64 ≤ 4.2 := by
      rw [show (64:ℝ)=2^6 by norm_num,log_pow]
      push_cast
      linarith only [log_two_lt_d9]
    have he : log (√N) ≤ 0.1*√(√N) := by linarith only [hc,hd,hb]
    apply (Chebyshev.psi_le (by linarith only [ha])).trans
    linarith only [mul_le_mul_of_nonneg_left he (sqrt_nonneg (√N)),
      sq_sqrt (sqrt_nonneg (N:ℝ)),mul_le_mul_of_nonneg_right h4 (sqrt_nonneg (N:ℝ))]
  have ht (j : ℕ) (hj : 3 ≤ j) : Chebyshev.psi ((N:ℝ)^(1 / (j:ℝ))) ≤ 0.1 * √N := by
    have hp : 0 < (N:ℝ) := by linarith only [hN]
    have hj' : 1/(j:ℝ) ≤ 1/3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hj)
    have hs : (100:ℝ)*(N:ℝ)^(1 / (j:ℝ)) ≤ √N := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity),Real.log_rpow hp,Real.log_sqrt hp.le]
      have hl : Real.log 100 ≤ 7 := by
        apply (Real.log_le_iff_le_exp (by norm_num)).mpr
        calc
          _ ≤ (2:ℝ)^7 := by norm_num
          _ ≤ (Real.exp 1)^7 := pow_le_pow_left₀ (by norm_num)
            (by linarith only [exp_one_gt_d9]) _
          _ = _ := by rw [←Real.exp_nat_mul]; norm_num
      linarith only [mul_le_mul_of_nonneg_right hj' (log_natCast_nonneg N),hl,hL]
    apply (Chebyshev.psi_le_const_mul_self (by positivity)).trans
    linarith only [hs,mul_le_mul_of_nonneg_right h4
      (by positivity : (0:ℝ) ≤ (N:ℝ)^(1 / (j:ℝ))),sqrt_nonneg (N:ℝ)]
  linarith only [Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (N:ℝ),
    h₂,ht 3 (by decide),ht 5 (by decide)]
set_option maxHeartbeats 5000000 in
private lemma error_at (hx : 0 < X) (hd : 0 < d) (hdx : d ≤ X)
    (χ : DirichletCharacter ℂ d) (N t : ℕ) :
    ‖(clean N X t : ℂ) * χ t - (raw X t : ℂ) * χ.primitiveCharacter t‖ ≤
      (if 0 < t ∧ ¬t.Prime then 2*vonMangoldt t else 0) +
      (if t ∣ N then 2*vonMangoldt t else 0) := by
  have hpos : 0 ≤ 2 * vonMangoldt t := mul_nonneg (by norm_num) vonMangoldt_nonneg
  have hlo : 0 ≤ (if 0 < t ∧ ¬t.Prime then 2*vonMangoldt t else 0) :=
    ite_nonneg hpos le_rfl
  have hhi : 0 ≤ (if t ∣ N then 2*vonMangoldt t else 0) := ite_nonneg hpos le_rfl
  by_cases ht : tent X t = 0
  · simpa only [clean,raw,ht,mul_zero,ite_self,Complex.ofReal_zero,zero_mul,sub_self,norm_zero]
      using add_nonneg hlo hhi
  obtain ⟨hlt,_⟩ := tent_support hx ht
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
  · rw [ite_eq_left (And.intro (hx.trans hlt) hp)]
    exact he.trans (le_add_of_nonneg_right hhi)
set_option maxHeartbeats 5000000 in
theorem clean_cost (hL : 106 ≤ Real.log N) (hn : 0 < N) (hx : 0 < X) (hd : 0 < d) (hdx : d ≤ X)
    (χ : DirichletCharacter ℂ d) :
    ‖transform N (clean N X) χ - transform N (raw X) χ.primitiveCharacter‖ ≤
      3.6 * √N + 2 * Real.log N := by
  have hpow : ∑ t ∈ (range N).filter (fun t => 0<t ∧ ¬t.Prime), vonMangoldt t ≤
      1.8 * √N := by
    apply le_trans _ (high_power (N:=N) hL (by exact_mod_cast hn))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro t ht
    obtain ⟨ht,h₁,h₂⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,(mem_range.mp ht).le⟩,h₂⟩
  have hdiv : ∑ t ∈ (range N).filter (fun t => t ∣ N), vonMangoldt t ≤ Real.log N := by
    rw [← vonMangoldt_sum]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
    intro t ht
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp ht).2,hn.ne'⟩
  rw [transform,transform,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ => error_at hx hd hdx χ N t)).trans ?_)
  rw [sum_add_distrib,← sum_filter,← sum_filter,← mul_sum,← mul_sum]
  linarith only [hpow,hdiv]
end
section
open Real
open SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
open scoped Classical
variable {N X n d f : ℕ}
lemma principal {χ : DirichletCharacter ℂ 1} (hp : χ.IsPrimitive)
    (hx : 0 < X) (hxn : X ≤ N) (hn : 10^8 ≤ N) :
    ‖Q X χ - centerTerm X 1‖ ≤ √N := by
  have he := lines.quadratic hx hp
  norm_num [C,eta,delta] at he
  have hg := rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hx : (1:ℝ) ≤ X)
    (by norm_num : -(1/4:ℝ) ≤ 0)
  norm_num at hg
  linarith only [he,hg,sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr hxn),Middle.root_size hn]
set_option maxHeartbeats 5000000 in
lemma raw_bound [NeZero f] (hL : 106 ≤ Real.log N) (hx : 10^8 ≤ X)
    (hn : 4*X ≤ N) (hf : (f:ℝ) ≤ √N)
    {χ : DirichletCharacter ℂ f} (hp : χ.IsPrimitive) :
    ‖transform N (raw X) χ - center X f‖ ≤ 1.087 * √N * Real.log N := by
  have hx' : 4*(X:ℝ) ≤ N := by exact_mod_cast hn
  have hs₁ : √X ≤ 0.5 * √N := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [hx']
  have hnx : 3*X ≤ N := by omega
  have hn' : 10^8 ≤ N := by omega
  rw [raw_transform hnx]
  by_cases hq : f = 1
  · subst f
    have h1 := principal hp (by omega : 0 < X) (by omega) hn'
    have h2 := principal hp (by omega : 0 < 2*X) (by omega) hn'
    have h3 := principal hp (by omega : 0 < 3*X) (by omega) hn'
    rw [center_eq,show Q X χ - 8 * Q (2*X) χ + 9 * Q (3*X) χ -
        (centerTerm X 1 - 8 * centerTerm (2*X) 1 + 9 * centerTerm (3*X) 1) =
        (Q X χ - centerTerm X 1) - 8 * (Q (2*X) χ - centerTerm (2*X) 1) +
          9 * (Q (3*X) χ - centerTerm (3*X) 1) by ring]
    apply (norm_add_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) le_rfl).trans
    rw [norm_mul,norm_mul]
    norm_num
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hL (sqrt_nonneg (N:ℝ)),sqrt_nonneg (N:ℝ)]
  rw [Q_eq_closed (by omega) χ,Q_eq_closed (by omega) χ,Q_eq_closed (by omega) χ,
    center,ite_eq_right hq,sub_zero]
  push_cast
  have hx'' : (2:ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  apply (tent_psi lines.complete hq hp hx'').trans
  have hf' := log_le_log (Nat.cast_pos.mpr (NeZero.pos f) : (0:ℝ) < f) hf
  rw [log_sqrt (by positivity)] at hf'
  linarith only [Middle.root_size hn',hs₁,
    mul_le_mul_of_nonneg_right hs₁ (log_natCast_nonneg f),
    mul_le_mul_of_nonneg_left hf' (sqrt_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_left hL (sqrt_nonneg (N:ℝ))]
set_option maxHeartbeats 5000000 in
lemma clean_bound [NeZero d] (hL : 106 ≤ Real.log N) (hd : (d:ℝ) ≤ √N)
    (χ : DirichletCharacter ℂ d) :
    ‖transform N (clean N (N/4)) χ - center (N/4) χ.conductor‖ ≤
      1.122 * √N * Real.log N := by
  have hn := Middle.size hL
  have hx : 10^8 ≤ N/4 := by omega
  have hxn : (1:ℝ) ≤ (↑(N/4 : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N/4 by omega)
  have hdx : d ≤ N/4 := by
    have hs : √N ≤ ((N/4:ℕ):ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      have hu : (N:ℝ) ≤ 4*((N/4:ℕ):ℝ)+3 := by exact_mod_cast (show N ≤ 4*(N/4)+3 by omega)
      have hl : (10:ℝ) ≤ ((N/4:ℕ):ℝ) := by exact_mod_cast (show 10 ≤ N/4 by omega)
      nlinarith only [hu,hl]
    exact_mod_cast hd.trans hs
  have hf : (χ.conductor : ℝ) ≤ √N :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) χ.conductor_dvd_level)).trans hd
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 := clean_cost (N:=N) (X:=N/4) hL (by omega) (by omega) (NeZero.pos _) hdx χ
  have h2 := raw_bound hL hx (by omega : 4*(N/4) ≤ N) hf χ.primitiveCharacter_isPrimitive
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (transform N (raw (N/4)) χ.primitiveCharacter) _).trans
  linarith only [h1,h2,
    mul_le_mul_of_nonneg_right (Middle.root_size (by omega : 10^8 ≤ N)) (log_natCast_nonneg N),
    mul_le_mul_of_nonneg_left hL (sqrt_nonneg (N:ℝ)),log_natCast_nonneg N]
end
end Spectral
namespace TAux
section
open Real
def a : ℝ := log (3/2)
lemma a_pos : 0 < a := Real.log_pos (by norm_num)
lemma a_lt_log_two : a < log 2 := Real.log_lt_log (by norm_num) (by norm_num)
lemma a_lt : a < 1 := a_lt_log_two.trans (by linarith only [Real.log_two_lt_d9])
lemma a_bounds : 0.4054 ≤ a ∧ a ≤ 0.4055 := by
  rw [a,Real.log_div (by norm_num) (by norm_num)]
  constructor <;> linarith only [Real.log_three_gt_d9,Real.log_three_lt_d9,
    Real.log_two_gt_d9,Real.log_two_lt_d9]
end
section
open Real MeasureTheory SmoothingLimit Set Filter
open scoped Topology
def side (z : ℂ) : ℂ :=
  ∫ t : ℝ in 0..a, (1 - (t:ℂ)/a) * Complex.exp (z*t)
lemma ac_ne : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr a_pos.ne'
set_option maxHeartbeats 5000000 in
lemma side_formula {z : ℂ} (hz : z ≠ 0) :
    side z = (Complex.exp (z*a) - 1 - z*a) / (a*z^2) := by
  let F : ℂ → ℂ := fun t => (1 + (a-t)*z) * Complex.exp (z*t) / (a*z^2)
  have hD (x : ℂ) : HasDerivAt F ((1 - x/a) * Complex.exp (z*x)) x := by
    have hE := (Complex.hasDerivAt_exp (z*x)).comp x (hasDerivAt_const_mul z)
    have h1 := ((((hasDerivAt_id' x).const_sub (a:ℂ)).mul_const z).const_add (1:ℂ))
    have h2 := (h1.mul hE).div_const (a*z^2)
    dsimp [Function.comp] at h2
    convert h2 using 1
    rw [eq_div_iff (mul_ne_zero ac_ne (pow_ne_zero 2 hz))]
    rw [show 1-x/a = ((a:ℂ)-x)/a by rw [sub_div,div_self ac_ne],
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff ac_ne]
    ring
  rw [side,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => F (t:ℂ)) (fun x _ => (hD (x:ℂ)).comp_ofReal)
    ((by fun_prop : Continuous (fun t : ℝ => (1 - (t:ℂ)/a) * Complex.exp (z*t))).intervalIntegrable _ _)]
  simp only [F,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  ring
lemma side_zero : side 0 = a/2 := by
  let F : ℂ → ℂ := fun t => t-t^2/(2*a)
  have hD (x : ℂ) : HasDerivAt F (1-x/a) x := by
    have h := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const (2*(a:ℂ)))
    convert h using 1
    norm_num
    field_simp [ac_ne]
  simp only [side,zero_mul,Complex.exp_zero,mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => F (t:ℂ)) (fun x _ => (hD (x:ℂ)).comp_ofReal)
    ((by fun_prop : Continuous (fun t : ℝ => 1 - (t:ℂ)/a)).intervalIntegrable _ _)]
  simp only [F,Complex.ofReal_zero]
  field_simp [ac_ne]
  ring
lemma side_real {x : ℝ} (hx : x ≠ 0) :
    side x = Complex.ofReal ((Real.exp (x*a)-1-x*a)/(a*x^2)) := by
  rw [side_formula (Complex.ofReal_ne_zero.mpr hx)]
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub,Complex.ofReal_exp]
  push_cast
  rfl
set_option maxHeartbeats 5000000 in
lemma side_norm_le {z : ℂ} (hz : z.re ≤ 0) : ‖side z‖ ≤ a := by
  have ha := a_pos
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=a) (C:=1) ?_).trans
  · rw [sub_zero,abs_of_pos ha,one_mul]
  intro t ht
  rw [uIoc_of_le ha.le] at ht
  change ‖(1 - (t:ℂ)/a) * Complex.exp (z*t)‖ ≤ 1
  rw [norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im,
    mul_zero,sub_zero,←Complex.ofReal_div,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ((div_le_one ha).mpr ht.2))]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (sub_le_self _ (div_nonneg ht.1.le ha.le))).trans
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz ht.1.le))
end
section
open Real SmoothingLimit
section
open scoped ComplexConjugate
variable {z : ℂ} {R : ℝ}
def rest (z : ℂ) : ℂ := (Complex.exp (z*a)-1)/(a*z^2)
def diff (R : ℝ) (z : ℂ) : ℂ := side z - side (z-R)
lemma side_split (hz : z ≠ 0) : side z = rest z - z⁻¹ := by
  rw [side_formula hz, rest, sub_div, show z*a / (a*z^2) = z⁻¹ by
    rw [div_eq_iff (mul_ne_zero ac_ne (pow_ne_zero 2 hz)), pow_two]
    calc
      z*a = (z⁻¹*z)*(z*a) := by rw [inv_mul_cancel₀ hz,one_mul]
      _ = _ := by ring]
lemma rest_bound (h : z.re ≤ 0) : ‖rest z‖ ≤ 2 / (a*‖z‖^2) := by
  have ha := a_pos
  have he : ‖Complex.exp (z*a)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg h ha.le
  rw [rest,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,norm_pow]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by rw [norm_one]; linarith)) (by positivity)
set_option maxHeartbeats 5000000 in
lemma side_nonneg (h : z.re = 0) : 0 ≤ (side z).re := by
  by_cases hz : z = 0
  · rw [hz, side_zero, Complex.div_ofNat_re, Complex.ofReal_re]
    exact (half_pos a_pos).le
  have ha := a_pos
  have he : (Complex.exp (z*a)).re ≤ 1 := by
    apply (Complex.re_le_norm _).trans
    rw [Complex.norm_exp]
    simp [Complex.mul_re,h]
  have hsq : z^2 = -((z.im:ℂ)^2) := by
    apply Complex.ext <;> simp [sq,Complex.mul_re,Complex.mul_im,h]
  rw [side_split hz,Complex.sub_re,Complex.inv_re,h,zero_div,sub_zero,rest,hsq,
    mul_neg,div_neg_eq_neg_div,Complex.neg_re,← Complex.ofReal_pow,
    ←Complex.ofReal_mul,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re]
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (by positivity))
set_option maxHeartbeats 5000000 in
lemma side_line_re_le (h : z.re = 0) (hR : 0 < R) :
    (side (z-R)).re ≤ (1+2/(a*R))*(R/(R^2+z.im^2)) := by
  have hz : (z-R).re = -R := by simp [h]
  have hne : z-(R:ℂ) ≠ 0 := fun e => by rw [e,Complex.zero_re] at hz; linarith
  have hsq : ‖z-R‖^2 = R^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hz]
    simp [sq]
  have hu := (Complex.re_le_norm (rest (z-R))).trans (rest_bound (show (z-R).re ≤ 0 by rw [hz]; linarith))
  rw [hsq] at hu
  rw [side_split hne,Complex.sub_re,Complex.inv_re,←Complex.sq_norm,hsq,hz]
  refine (sub_le_sub hu le_rfl).trans (le_of_eq ?_)
  have ha := a_pos
  field_simp
  ring
end
section
variable {z : ℂ} {R : ℝ}
lemma shift_norm (h : z.re ≤ 0) (hR : 0 ≤ R) : ‖z‖ ≤ ‖z-R‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg h hR,sq_nonneg R]
set_option maxHeartbeats 5000000 in
lemma diff_quad (h : z.re ≤ 0) (hR : 0 < R) (hz : z ≠ 0) :
    ‖diff R z‖ ≤ (4/a+R)/‖z‖^2 := by
  have hn := norm_pos_iff.mpr hz
  have hs := shift_norm h hR.le
  have hg : z-(R:ℂ) ≠ 0 := norm_pos_iff.mp (hn.trans_le hs)
  have hd : diff R z = rest z - rest (z-R) + (R:ℂ)/(z*(z-R)) := by
    rw [diff,side_split hz,side_split hg,show (R:ℂ)/(z*(z-R)) = (z-R)⁻¹-z⁻¹ by
      rw [div_eq_iff (mul_ne_zero hz hg),sub_mul]
      rw [mul_left_comm,inv_mul_cancel₀ hg,inv_mul_cancel_left₀ hz]
      ring]
    ring
  have hb := rest_bound (show (z-R).re ≤ 0 by rw [Complex.sub_re,Complex.ofReal_re]; linarith)
  have ha := a_pos
  have hu : ‖rest (z-R)‖ ≤ 2/(a*‖z‖^2) :=
    hb.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hs 2) ha.le))
  rw [hd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,norm_mul]
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add (rest_bound h) hu))
    (div_le_div_of_nonneg_left hR.le (sq_pos_of_pos hn)
      (show ‖z‖^2 ≤ ‖z‖*‖z-R‖ by rw [sq]; exact mul_le_mul_of_nonneg_left hs hn.le))).trans
  exact le_of_eq (by ring)
lemma norm_line (h : z.re = 0) : ‖z‖^2 = z.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,h]
  ring
lemma shift_re (h : z.re = 0) (hR : 0 ≤ R) : (z-R).re ≤ 0 := by simpa [h] using hR
set_option maxHeartbeats 5000000 in
lemma diff_decay (h : z.re = 0) (hR : 0 < R) :
    ‖diff R z‖ ≤ (4 + 2*(4/a+R))/(1+z.im^2) := by
  have ha := a_pos
  by_cases hu : 1 ≤ z.im^2
  · have hn : z ≠ 0 := fun hz => by norm_num [hz] at hu
    have hd := diff_quad h.le hR hn
    rw [norm_line h] at hd
    have hv : 0 < z.im^2 := zero_lt_one.trans_le hu
    refine hd.trans ((div_le_div_iff₀ hv (by positivity)).mpr ?_)
    nlinarith only [hv,mul_nonneg (show 0 ≤ 4/a+R by positivity) (sub_nonneg.mpr hu)]
  · have hd := (norm_sub_le (side z) (side (z-R))).trans
      (add_le_add (side_norm_le h.le) (side_norm_le (shift_re h hR.le)))
    refine hd.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    nlinarith only [a_lt,lt_of_not_ge hu,mul_nonneg ha.le (sub_nonneg.mpr (le_of_not_ge hu)),
      show 0 ≤ 4/a+R by positivity]
end
end
section
open MeasureTheory SmoothingLimit Real Set Filter
section
set_option maxHeartbeats 5000000 in
lemma lap_interval {f : ℝ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (hf : tsupport f ⊆ Icc u v) (z : ℂ) :
    smoothlimit_laplace f z = ∫ t in u..v, f t * Complex.exp (z*t) := by
  rw [smoothlimit_laplace,intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Icc u v
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    dsimp only
    rw [show f x = 0 from by
      by_contra he
      exact hx (hf (subset_closure (show x ∈ Function.support f from he))),zero_mul]
def aux (R d t : ℝ) : ℂ :=
  ↑(max 0 (1-(t-d)/a) * (1 - exp (-R * max 0 (t-d))) * exp (-(t-d)/2) : ℝ)
lemma aux_continuous (R d : ℝ) : Continuous (aux R d) := by unfold aux; fun_prop
lemma aux_before {t d : ℝ} (h : t ≤ d) (R : ℝ) : aux R d t = 0 := by
  simp [aux,max_eq_left (sub_nonpos.mpr h)]
lemma aux_after {t d : ℝ} (h : a+d ≤ t) (R : ℝ) : aux R d t = 0 := by
  have h0 : 1-(t-d)/a ≤ 0 := sub_nonpos.mpr ((one_le_div a_pos).mpr (by linarith))
  simp [aux,max_eq_left h0]
lemma aux_support (R d : ℝ) : tsupport (aux R d) ⊆ Icc d (a+d) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  exact ⟨le_of_not_gt (fun h => hx (aux_before h.le R)),
    le_of_not_gt (fun h => hx (aux_after h.le R))⟩
lemma aux_near (R d : ℝ) {x : ℝ} (hx : x ∈ Icc 0 a) :
    aux R d (x+d) = ((1 - (x:ℂ)/a) * (1 - Complex.exp (-(R:ℂ)*x))
      * Complex.exp (-(x:ℂ)/2)) := by
  rw [aux, add_sub_cancel_right,max_eq_right hx.1,
    max_eq_right (sub_nonneg.mpr ((div_le_one a_pos).mpr hx.2))]
  push_cast
  rfl
set_option maxHeartbeats 5000000 in
lemma aux_laplace (R d : ℝ) (z : ℂ) :
    smoothlimit_laplace (aux R d) z = Complex.exp (z*d) * diff R (z-1/2) := by
  have hp := a_pos
  rw [lap_interval (by linarith : d ≤ a+d) (aux_support R d)]
  have h := intervalIntegral.integral_comp_add_right
    (f:=fun x : ℝ => aux R d x * Complex.exp (z*x)) (a:=0) (b:=a) d
  rw [zero_add] at h
  rw [← h,diff,side,side,← intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le hp.le] at hx
  rw [aux_near R d hx, Complex.ofReal_add]
  rw [show z*((x:ℂ)+d) = z*d + z*x by ring,
    show (z-1/2)*(x:ℂ) = -(x:ℂ)/2 + z*x by ring,
    show (z-1/2-(R:ℂ))*(x:ℂ) = -(x:ℂ)/2 + z*x + -(R:ℂ)*x by ring]
  simp only [Complex.exp_add]
  ring
lemma aux_empty {d : ℝ} (hd : 0 < d) (hsm : a+d < log 2) (R : ℝ)
    (q : ℕ) (χ : DirichletCharacter ℂ q) :
    smoothlimit_primeSum (smoothlimit_gm_coefficient χ) (aux R d) = 0 := by
  have hh (n : ℕ) : aux R d (log n) = 0 := by
    rcases n with _|_|n
    · exact aux_before (by simpa using hd.le) R
    · exact aux_before (by simpa using hd.le) R
    · apply aux_after _ R
      exact hsm.le.trans (log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n+2 by omega)))
  simp [smoothlimit_primeSum,hh]
end
section
open scoped Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {R : ℝ}
section
def cTerm (χ : DirichletCharacter ℂ q) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  smoothlimit_gm_multiplicity χ z * F z
def zTerm (χ : DirichletCharacter ℂ q) (F : ℂ → ℂ) (z : poissonlimit_zeros χ) : ℂ :=
  (analyticOrderNatAt χ.LFunction z.val : ℂ) * F z.val
def onLine (R : ℝ) (z : ℂ) : ℂ := diff R (z-1/2)
def triv (χ : DirichletCharacter ℂ q) (R : ℝ) (j : ℕ) : ℂ :=
  onLine R (GoldbachR581.dirichletTrivialZero χ j)
set_option maxHeartbeats 5000000 in
lemma cTransfer (χ : DirichletCharacter ℂ q) (F : ℂ → ℂ) :
    (Summable (fun z => ‖zTerm χ F z‖) ↔ Summable (fun z => ‖cTerm χ F z‖)) ∧
    (∑' z, cTerm χ F z) = (∑' z, zTerm χ F z) := by
  classical
  let A : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0}
  let G := fun z : ℂ => (analyticOrderNatAt χ.LFunction z : ℂ) * F z
  have h (z : ℂ) : cTerm χ F z = A.indicator G z := by
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz,cTerm,smoothlimit_gm_multiplicity,ite_eq_left (show 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 from hz)]
    · rw [indicator_of_notMem hz,cTerm,smoothlimit_gm_multiplicity,ite_eq_right (show ¬(0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) from hz),zero_mul]
  have hn (z : ℂ) : ‖cTerm χ F z‖ = A.indicator (fun w => ‖G w‖) z := by
    by_cases hz : z ∈ A <;> simp [h,hz]
  constructor
  · simp_rw [hn]
    exact summable_subtype_iff_indicator (s := A) (f:= fun w => ‖G w‖)
  · simp_rw [h]
    rw [← tsum_subtype]
    rfl
set_option maxHeartbeats 5000000 in
lemma summable_diff (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (hR : 0 < R) :
    Summable (fun z => ‖cTerm χ (onLine R) z‖) := by
  have ha := a_pos
  have hu := DirichletPoisson.poisson_zero_envelope hp (show (0:ℝ)<1 by norm_num)
    (show 0 < 4+2*(4/a+R) by positivity)
  rw [←(cTransfer χ _).1]
  refine hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
  have hz := smoothlimit_gm_line grh hp z.property
  have hh : (z.val-1/2).re = 0 := by simp [hz]
  rw [zTerm,norm_mul,Complex.norm_natCast,one_pow]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa [onLine] using diff_decay hh hR
omit [NeZero q] in
lemma triv_re (χ : DirichletCharacter ℂ q) (j : ℕ) :
    (GoldbachR581.dirichletTrivialZero χ j).re ≤ -(2 * (j : ℝ)) := by
  classical
  unfold GoldbachR581.dirichletTrivialZero
  split_ifs <;> simp [Complex.mul_re]
omit [NeZero q] in
set_option maxHeartbeats 5000000 in
lemma summable_triv (χ : DirichletCharacter ℂ q) (hR : 0 < R) :
    Summable (fun j => ‖triv χ R j‖) := by
  have ha := a_pos
  have hs : Summable (fun j : ℕ => (((j:ℝ)+1)^2)⁻¹) := by
    have ht : Summable (fun j : ℕ => ((j:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 ht
  refine (hs.mul_left (4*(4/a+R))).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
  let z := GoldbachR581.dirichletTrivialZero χ j - 1/2
  have hz : z.re ≤ -((j:ℝ)+1)/2 := by
    simp only [z,Complex.sub_re,Complex.div_ofNat_re,Complex.one_re]
    linarith only [triv_re χ j,Nat.cast_nonneg (α:=ℝ) j]
  have hb : ((j:ℝ)+1)/2 ≤ ‖z‖ := by
    apply le_trans _ (Complex.abs_re_le_norm z)
    exact le_trans (by linarith only [hz]) (neg_le_abs z.re)
  have hn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hb
  apply (diff_quad (by linarith only [hz,Nat.cast_nonneg (α:=ℝ) j] : z.re ≤ 0) hR (norm_pos_iff.mp hn)).trans
  have hc : 0 < ((j:ℝ)+1)/2 := by positivity
  exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc)
    (pow_le_pow_left₀ hc.le hb 2)).trans (le_of_eq (by rw [div_pow, div_div_eq_mul_div]; simp only [div_eq_mul_inv];ring))
end
section
variable {ι : Type} {F z : ι → ℂ}
def move (F z : ι → ℂ) (d : ℝ) (i : ι) : ℂ := Complex.exp (z i*d)*F i
lemma move_bound (hb : ∀ i, F i ≠ 0 → (z i).re ≤ 1) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1)
    (i : ι) : ‖move F z d i‖ ≤ exp 1 * ‖F i‖ := by
  by_cases h : F i = 0
  · simp [move,h]
  rw [move,norm_mul,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.exp_le_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact (mul_le_of_le_one_left hd (hb i h)).trans hu
lemma move_limit (hb : ∀ i, F i ≠ 0 → (z i).re ≤ 1) (hs : Summable (fun i => ‖F i‖)) :
    Tendsto (fun d : ℝ => ∑' i, move F z d i) (𝓝[>] 0) (𝓝 (∑' i, F i)) := by
  apply tendsto_tsum_of_dominated_convergence (hs.mul_left (exp 1))
  · intro i
    have hu : Continuous (fun d : ℝ => move F z d i) := by unfold move; fun_prop
    simpa [move] using hu.continuousWithinAt (s:=Ioi 0) (x:=0) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with d hd hu
    exact move_bound hb (le_of_lt hd) (le_of_lt hu)
lemma cRe (χ : DirichletCharacter ℂ q) (R : ℝ) (z : ℂ) :
    cTerm χ (onLine R) z ≠ 0 → z.re ≤ 1 := by
  by_contra! h
  exact h.1 (by simp [cTerm,smoothlimit_gm_multiplicity,not_lt.mpr h.2.le])
def pole (q : ℕ) (R : ℝ) : ℂ := if q=1 then onLine R 1 else 0
set_option maxHeartbeats 5000000 in
lemma aux_shift (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (hR : 0 < R)
    {d : ℝ} (hd : 0 < d) (ha : a+d < log 2) :
    (∑' z, move (cTerm χ (onLine R)) id d z) =
      Complex.exp d * pole q R - ∑' j, move (triv χ R) (GoldbachR581.dirichletTrivialZero χ) d j := by
  have hu : d ≤ 1 := by linarith only [ha,a_pos,log_two_lt_d9]
  have hs := ((summable_diff grh hp hR).mul_left (exp 1)).of_nonneg_of_le
    (fun z : ℂ => norm_nonneg (move (cTerm χ (onLine R)) id d z)) (move_bound (cRe χ R) hd.le hu)
  have he (z : ℂ) :
      GoldbachR581.dirichletCriticalZeroTerm χ (smoothlimit_laplace (aux R d)) z =
        move (cTerm χ (onLine R)) id d z := by
    rw [←smoothlimit_gm_term_eq,aux_laplace,move,cTerm,onLine,id_eq,mul_left_comm]
  have h := smoothlimit_gm_continuous_formula grh hp (aux_continuous R d)
    hd (aux_support R d) (by simpa only [he] using hs)
  rw [aux_empty hd ha R q χ] at h
  simp_rw [he,aux_laplace] at h
  rw [eq_comm,sub_eq_zero] at h
  rw [←h,pole]
  simp only [move,triv,onLine,one_mul,mul_ite,mul_zero]
set_option maxHeartbeats 5000000 in
lemma aux_limit (grh : smoothlimit_grh) (hp : χ.IsPrimitive) (hR : 0 < R) :
    (∑' z, zTerm χ (onLine R) z) = pole q R - ∑' j, triv χ R j := by
  have hc := move_limit (z:=id) (cRe χ R) (summable_diff grh hp hR)
  have ht := move_limit (z:=GoldbachR581.dirichletTrivialZero χ)
    (fun j _ => (triv_re χ j).trans (by linarith only [Nat.cast_nonneg (α:=ℝ) j])) (summable_triv χ hR)
  have hu : Tendsto (fun d : ℝ => Complex.exp (d:ℂ)*pole q R) (𝓝[>] 0) (𝓝 (pole q R)) := by
    have he : Continuous (fun d : ℝ => Complex.exp (d:ℂ)*pole q R) := by fun_prop
    simpa using (he.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  rw [←(cTransfer χ _).2]
  apply tendsto_nhds_unique hc
  apply (hu.sub ht).congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr a_lt_log_two))] with d hd hu
  exact (aux_shift grh hp hR hd (by change d < log 2-a at hu;linarith)).symm
end
end
end
end TAux
end ChenTent
namespace SignedReflection.Reciprocal.S09.Middle.Restart250
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Packets.HalfLine.TFinite
def setup : OpeningGroup := ⟨250,280,32,4481,318854853617829,6305039478318696,9600,256,5328730941332315,45845289⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hv : setup.valid = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc : setup.certificate = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem hc' : (zP3 setup).verified false = true := by decide +kernel
def p := job (zP3 setup) false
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
def p448:CPX p:=by
 have h:=prep p384 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p512:CPX p:=by
 have h:=prep p448 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p544:CPX p:=by
 have h:=prep p512 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p576:CPX p:=by
 have h:=prep p544 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p608:CPX p:=by
 have h:=prep p576 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p640:CPX p:=by
 have h:=prep p608 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p645:CPX p:=by
 have h:=prep p640 5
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
def q832:CPX q:=by
 have h:=prep q768 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q896:CPX q:=by
 have h:=prep q832 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q960:CPX q:=by
 have h:=prep q896 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q1024:CPX q:=by
 have h:=prep q960 64
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q1056:CPX q:=by
 have h:=prep q1024 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q1088:CPX q:=by
 have h:=prep q1056 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q1120:CPX q:=by
 have h:=prep q1088 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q1152:CPX q:=by
 have h:=prep q1120 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q1184:CPX q:=by
 have h:=prep q1152 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def q1190:CPX q:=by
 have h:=prep q1184 6
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 8 32000 0x5804b805004b505804b105004ae04804ab04804a804004a504004a2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 798 1343 true block0 :=
  restart p544.ok q1024.ok (by decide +kernel)
def block1:=openRows 1 32608 0x6004bc
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 798 1343 true block1 :=
  restart p544.ok q1056.ok (by decide +kernel)
def block2:=openRows 6 32704 0x7804d506804d007004cc06804c806004c406004c0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b2 : RowsOK setup 798 1343 true block2 :=
  restart p576.ok q1056.ok (by decide +kernel)
def block3:=openRows 6 33336 0x9004f408804ef08804e90800ce407804df07804da
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b3 : RowsOK setup 798 1343 true block3 :=
  restart p576.ok q1088.ok (by decide +kernel)
def block4:=openRows 5 34120 0xb805160b0050e0a805070a0050109804fa
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b4 : RowsOK setup 798 1343 true block4 :=
  restart p608.ok q1120.ok (by decide +kernel)
def block5:=openRows 3 34960 0xd0052e0c805250c0051d
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b5 : RowsOK setup 798 1343 true block5 :=
  restart p608.ok q1152.ok (by decide +kernel)
def block6:=openRows 1 35560 0xd80536
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b6 : RowsOK setup 798 1343 true block6 :=
  restart p640.ok q1152.ok (by decide +kernel)
def block7:=openRows 1 35776 0x400d3f
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b7 : RowsOK setup 798 1343 true block7 :=
  restart p640.ok q1184.ok (by decide +kernel)
def table := (((block0 ++ block1) ++ (block2 ++ block3)) ++ ((block4 ++ block5) ++ (block6 ++ block7)))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 798 1343 true table = true :=
  (((b0.join b1).join (b2.join b3)).join ((b4.join b5).join (b6.join b7))).entire p645.ok q1190.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end SignedReflection.Reciprocal.S09.Middle.Restart250
end
