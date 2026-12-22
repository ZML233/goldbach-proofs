import Conjectures.Goldbach.ZwsAllSpectral.High102P09

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace ChenTent.Late.Core.Chord
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale)
variable {E : ℝ} {N q : ℕ}
set_option maxHeartbeats 5000000 in
theorem row_cut (hθ : Theta (A (log N))) (hE : 0 ≤ E)
    (ht2 : T2 (A (log N)) E) (hn : 0 < N) (hL : 108 ≤ log N) (hU : log N ≤ 180)
    (hq : q.Prime) (hlog : log q ≤ log N / 3)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 36)
    (hc : k*((B (log N) q-A (log N))/A (log N))*
      (log ((B (log N) q-A (log N))/A (log N))+E) ≤ 1) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ A (log N) < log p) :
    (∑ r ∈ S, ∑ s ∈ S, test (A (log N)) (alpha N) (scale N q r) s) ≤
      priceAt (A (log N)) k/6 * ((N:ℝ)/q) * (log ((B (log N) q - A (log N))/A (log N)) + E) := by
  let u := A (log N)
  let b := B (log N) q - u
  have ha := band (large_nat hL)
  have hu : 36 ≤ u := by unfold u A; linarith
  have hu' : u ≤ 60 := by unfold u A; linarith
  have hb : u ≤ b := by unfold b B u A; linarith
  have ht := four_variable hE ht2 hu hu' hb hk hk' hc S hs
  have h := sum_le_sum (s:=S) (fun r hr => row_term_four hθ ha hu hn hq hs (hs r hr).1)
  rw [←mul_sum] at h
  exact (h.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq (by unfold b u; ring)
end ChenTent.Late.Core.Chord
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Resolvent SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V)
open SignedReflection.Reciprocal.Clock (P)
open Real Targets
variable {M ξ A u : ℝ}
theorem t2_36 {v : ℝ} (g : GRH) (hu : 36 ≤ u) (huv : u ≤ v)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ exp u ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp v) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ log (v/u) + 1/10000000 := by
  have he : (50000000:ℝ) ≤ exp (36/2) := by
    simpa only [Nat.cast_ofNat] using Ratio.root_cert 36 50000000 (by norm_num)
  have h := t2_thresholds g (by linarith : 13 ≤ u) huv (a:=36) (b:=36)
    (by norm_num) (by norm_num) hu (hu.trans huv) (by norm_num) (by norm_num) he he s hs
  exact h.trans (add_le_add le_rfl (by norm_num))
end SignedReflection.Reciprocal.S09
namespace ChenTent.Late.Cut
section
open ChenTent.Cut (unit)
open ChenTent.Late.Deep (theta_uniform)
open ChenTent.Late.Core (A)
open ChenTent.Late.Core.Chord (row_cut priceAt)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
set_option maxHeartbeats 5000000 in
theorem per_prime (g : GRH) (hn : 0 < N) (hL : 111 ≤ log N) (hU : log N ≤ 180)
    (hq : q.Prime) (hl : log q ≤ log N/3)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 36)
    (hc : k*((B (log N) q-A (log N))/A (log N))*
      (log ((B (log N) q-A (log N))/A (log N))+1/10000000) ≤ 1) (d : Cell)
    (hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p) :
    log N / 4 * longMass d N q ≤
      (N:ℝ)/12 * (priceAt (A (log N)) k * unit (log N) q) := by
  have hb : 0 < B (log N) q := by unfold B; linarith
  have hu : 36 ≤ A (log N) := by unfold A; linarith only [hL]
  have ha : 0 < A (log N) := by linarith only [hu]
  have hs₀ : ∀ p ∈ d.long, A (log N) ≤ log p := fun p hp => (hs p hp).2.le
  have he : B (log N) q * longMass d N q ≤
      2 * ∑ r ∈ d.long, ∑ s ∈ d.long, Core.Chord.test (A (log N)) (alpha N) (scale N q r) s := by
    unfold longMass
    simp only [mul_sum]
    have h := sum_le_sum (s := d.long) fun r hr => sum_le_sum (s := d.long) fun s h =>
      Core.Chord.symmetric d (band (Core.Chord.large_nat (N:=N) (by linarith only [hL]))) hn hq hb.le ha (hs r hr).1 (hs s h).1 (hs₀ r hr) (hs₀ s h)
    simp only [sum_add_distrib] at h
    have ht : (∑ r ∈ d.long, ∑ s ∈ d.long, Core.Chord.test (A (log N)) (alpha N) (scale N q s) r) =
        ∑ r ∈ d.long, ∑ s ∈ d.long, Core.Chord.test (A (log N)) (alpha N) (scale N q r) s := sum_comm
    rw [ht,← two_mul] at h
    simpa only [mul_sum] using h
  have hrow := row_cut (E:=1/10000000) (theta_uniform g (by linarith only [hu]))
    (by norm_num) (fun hh s hp => S09.t2_36 g hu hh s hp) hn
    (by linarith only [hL]) hU hq hl hk hk' hc d.long hs
  have h₁ := he.trans (mul_le_mul_of_nonneg_left hrow (by norm_num))
  apply le_of_mul_le_mul_left _ hb
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ log N / 4 by linarith)
  unfold unit
  unfold A at h₂ ⊢
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hq.pos
  field_simp at h₂ ⊢
  linarith only [h₂]
end
section
open ChenTent.Cut (unit grid price box fee Local fits)
open ChenTent.Late.Core (A)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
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
theorem cell_main {H P : ℕ} (hf : fits H P = true) (hh : 0 < H)
    (hmax : log N/3 ≤ H) (g : GRH) (hL : 111 ≤ log N) (hU : log N ≤ 180) (d : Cell) (hb : d.b = log N)
    (hz : 0.089 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * ((P:ℝ)/2000000) := by
  have hn : 0 < N := by have := Core.Chord.large_nat (N:=N) (by linarith only [hL]); omega
  have hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p := by
    intro p hp
    obtain ⟨_,hpr,hlo,-⟩ := mem_filter.mp hp
    exact ⟨hpr,hy.trans_lt hlo⟩
  have hy' : log N/3 ≤ d.Y := by linarith only [hy,d.hpos]
  have hshort : ∀ q ∈ d.short N, Nat.Prime q ∧ 0.089*log N < log q ∧ log q ≤ log N/3 :=
    fun _ hq => short_interval d hb hz hy' hq
  let w := fun q => log N / 4 * longMass d N q / ((N:ℝ)/12)
  have hN : (0:ℝ) < N := by positivity
  have hw : Local (log N) (d.short N) w H := by
    intro q hq i hi hlu hhu
    have ha : 36 ≤ log N / 3 := by linarith
    obtain ⟨hk,hk',-⟩ := fee hf hi ha hmax
    obtain ⟨hc,hw⟩ := box hf ha hmax hi hlu hhu
    unfold w
    rw [div_le_iff₀ (by positivity),mul_comm _ ((N:ℝ)/12)]
    exact (per_prime g hn hL hU (hshort q hq).1 (hshort q hq).2.2 hk hk' hc d hs).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have h₁ := (grid hw hf g hL hshort).trans (price hf hh)
  have he : d.tL N (fun _ => 1) = ∑ q ∈ d.short N, log N / 4 * longMass d N q := by
    rw [tL_eq,hb,mul_sum]
    simp only [longMass,Nat.cast_mul,mul_one]
  unfold w at h₁
  rw [←sum_div,div_le_iff₀ (by positivity),←he] at h₁
  linarith only [h₁]
theorem cell_main_low (g : GRH) (hL : 111 ≤ log N) (hU : log N ≤ 135) (d : Cell) (hb : d.b = log N)
    (hz : 0.089 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * 0.27571 := by
  have h := cell_main ChenTent.Cut.low (by decide) (by push_cast; linarith : log N/3 ≤ (45:ℕ))
    g hL (by linarith) d hb hz hy
  push_cast at h
  linarith only [h,Nat.cast_nonneg (α:=ℝ) N]
theorem cell_main_high (g : GRH) (hL : 111 ≤ log N) (hU : log N ≤ 162) (d : Cell) (hb : d.b = log N)
    (hz : 0.089 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * 0.27664 := by
  have h := cell_main ChenTent.Cut.high (by decide) (by push_cast; linarith : log N/3 ≤ (54:ℕ))
    g hL (by linarith) d hb hz hy
  push_cast at h
  linarith only [h,Nat.cast_nonneg (α:=ℝ) N]
end
end ChenTent.Late.Cut
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
section
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset
variable {c : Cell} {N d : ℕ} {H S G m y M t ratio : ℝ}
open SpectralChen.Intervals SmoothingLimit
theorem Rate.cut_wide (hH : 111 ≤ H) (h : ∀ d : ℕ, c.T5 d 0.288 2.17) :
    Rate c H 0.814 := by
  refine ⟨by norm_num,fun d hd => ⟨0.288,2.17,2.17+0.288*(H/2),by norm_num,by norm_num,h d,
    by linarith only [hH],by linarith only [hd],?_⟩⟩
  unfold moment Moment.price
  nlinarith only [sq_nonneg (H-111), hH]
theorem Rate.cut_wide_122 (hH : 122 ≤ H) (h : ∀ d : ℕ, c.T5 d 0.288 2.17) :
    Rate c H 0.8 := by
  refine ⟨by norm_num,fun d hd => ⟨0.288,2.17,2.17+0.288*(H/2),by norm_num,by norm_num,h d,
    by linarith only [hH],by linarith only [hd],?_⟩⟩
  unfold moment Moment.price
  nlinarith only [sq_nonneg (H-122), hH]
set_option maxHeartbeats 5000000 in
theorem Rate.cut_wide_control (hr : Rate c H ratio) (hL : 111 ≤ log N) (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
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
  have hm := c.tT8_T9_two (ChenTent.Late.band (ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [hL]))) hn hz hD hY hd hc hj hb₁ ht hLJ hC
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
theorem cut_product_cost (hL : 111 ≤ log N) (haR : Rate c H ratio) (he : P ++ seven = J ++ I) (ha : A.Sublist J)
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
  exact haR.cut_wide_control hL h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc r.short r.height hb
set_option maxHeartbeats 5000000 in
theorem cut_update (hL : 111 ≤ log N) (haR : Rate c H ratio) (hm : 0 < m) (hM : ratio*m ≤ M) {U : Bounds} (he : P ++ seven = J ++ I)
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
  have hh := h.price (B:=V) (key:=key) r.length (fun _ => h.cut_product_cost r hL haR he)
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
theorem cut_reflected_head {c : Cell} {N : ℕ} {P : List ℕ} {ξ S G m M C key : ℝ}
    (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G m₀ M)
    (hL : 111 ≤ log N) (haR : Rate c H ratio) (hm : 0 < m) (hM : ratio*m ≤ M)
    (he : P ++ seven = J ++ I)
    (hh : Head 1.007 w H (13*H) (productPrice w H S G m) I U) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t w J I U := by
  have hcap := h.finite_product_cap (key:=key)
  exact hh.covers hcap.coeff (r.time.trans (by linarith only [r.within,r.height]))
    he hcap.odd hcap.cap_bound (h.product_seed r.height) (fun he hc => h.cut_update r hL haR hm hM he hc)
end
section
open SpectralChen.Intervals.Rows (B B_pos V V_pos tripleWeight)
open SpectralChen.Intervals.Rows.Quadratic (starred)
open Real SignedStep
variable {N q k : ℕ} {P : List ℕ} {z key t w : ℝ} {U : Bounds}
namespace MidInput
variable {c : Cell} {C M a ξ : ℝ} (h : MidInput c N P C M)
include h
set_option maxHeartbeats 5000000 in
theorem cut_triple_bound (hn : 4 ≤ N) (hL : 111 ≤ log N)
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
end SpectralChen.Resolvent.Finite
namespace SignedReflection.Reciprocal.S09.Inset
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
def mainFee (b : Bool) : ℝ := if b then 0.27664 else 0.27571
def ratioFee (b : Bool) : ℝ := if b then 1.00154 else 1.00522
def scaler (b : Bool) (N : ℕ) (c : Cell) := if b then scale13 N c else scale11 N c
lemma mainFee_pos (b : Bool) : 0 < mainFee b := by cases b <;> norm_num [mainFee]
variable {b : Bool}
structure Scene (b : Bool) (N : ℕ) (c : Cell) (ξ : ℝ) : Prop where
  large : 124 ≤ log N
  limited : log N ≤ 162
  top : c.b = log N
  width : c.h = 1/64
  start : 0.089 * log N ≤ c.Z
  stop : c.Z ≤ 0.09 * log N
  floor : log N/3 ≤ c.Y-c.h
  ceil : c.Y ≤ 0.35 * log N
  early : 0.126 * log N ≤ ξ
  late : ξ ≤ 0.20 * log N
  above : 17 ≤ ξ
  small : b = false → log N ≤ 135
  high : b = true → 150 ≤ log N
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
lemma short_mass (G : GRH) : Fourier.mass (c.short N) ≤ 1.4 := by
  have hL := d.large
  have ha : 9.875 ≤ 0.089*log N := by linarith
  have hb : 0.089*log N ≤ log N/3 := by linarith
  have h₁ := S09.t2_grid G ha hb
    (c.short N) (by
      intro p hp
      obtain ⟨hpr,hz,hu⟩ := ChenTent.Late.Cut.short_interval c d.top d.start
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
lemma input (G : GRH) : MidInput c N (P ξ) (scaler b N c) (mainFee b) := by
  have hL := d.large
  have hn : 0 < N := by have := ChenTent.Late.Core.Chord.large_nat (N:=N) (by linarith only [hL]); omega
  have hz : 9.875 ≤ c.Z := by linarith [d.start]
  have hz₁ : 11 ≤ c.Z := by linarith [d.start]
  have hcut : 2 ≤ c.z := cut_big hz
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have hm : c.Z ≤ ξ := by linarith [d.early,d.stop]
  have hw : ξ ≤ c.Y-c.h := by linarith [d.floor,d.late]
  have hpr : ∀ p, p ∈ P ξ ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ :=
    fun _ => Grid.mem_P_seven hξ
  refine ⟨hn,by linarith,by linarith [d.top],by cases b <;> norm_num [mainFee],hcut,hm.trans hw,
    by linarith [d.top,d.floor,d.width],P_seven_nodup ξ,
    fun p hp => ⟨((hpr p).mp hp).1,((hpr p).mp hp).2.1⟩,?_,?_,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (Grid.v_lower G hξ) (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [d.late,hL]
  · cases b
    · exact S09.scale11_pos G c hz₁ N
    · exact S09.scale13_pos G c (by linarith only [d.start,d.high rfl]) N
  · rw [mul_comm]
    cases b
    · exact ChenTent.Late.Cut.cell_main_low G (by linarith) (d.small rfl) c d.top d.start d.floor
    · exact ChenTent.Late.Cut.cell_main_high G (by linarith) d.limited c d.top d.start d.floor
  · cases b
    · exact reflected_survival11 d.top.ge hz₁ (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
    · exact reflected_survival13 d.top.ge (by linarith only [d.start,d.high rfl]) (by linarith [d.top,d.width,d.floor,d.start])
        hm hw hcut (hm.trans hw) (P_seven_nodup ξ) (P_seven_nodup c.Z) hpr
        (fun _ => Grid.mem_P_seven hz)
end Scene
end SignedReflection.Reciprocal.S09.Inset
section
open SignedReflection.Reciprocal.S09.Near (tr)
section
noncomputable section
namespace SignedReflection.Reciprocal.S09.Inset
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
variable {b : Bool}
def mCode (b : Bool) : ℕ := if b then 27664 else 27571
def ratioCode (b : Bool) : ℕ := if b then 100154 else 100522
lemma m_repr (b : Bool) : (mCode b:ℝ) = mainFee b * 100000 := by
  cases b <;> norm_num [mainFee,mCode]
lemma ratio_repr (b : Bool) : (ratioCode b:ℝ) = ratioFee b * 100000 := by
  cases b <;> norm_num [ratioFee,ratioCode]
def Adequate (b : Bool) (N : ℕ) (z : OpeningGroup) : Prop :=
  ∀ {c : Cell} {ξ : ℝ}, Scene b N c ξ → c.b ≤ z.H →
    ∃ u : ℝ, Rate c z.H u ∧ u*val z.m ≤ (mainFee b)
set_option maxHeartbeats 5000000 in
theorem adequate_low (hn : 80000*z.m ≤ mCode b*S) : Adequate b N z := by
  intro c ξ d h
  have hl := d.large
  have hs := d.top
  refine ⟨0.8,Rate.cut_wide_122 (by linarith only [h,hs,hl]) ?_,?_⟩
  · refine c.tight_low_T5_strong ChenTent.lines.complete d.width ?_ ?_ ?_
    · unfold Cell.lo; linarith [d.floor]
    · unfold Cell.U; linarith [d.ceil,d.stop]
    · unfold Cell.hi Cell.U Cell.lo; linarith [d.floor,d.width,d.start]
  · have he : (80000:ℝ)*z.m ≤ mCode b*S := by exact_mod_cast hn
    rw [m_repr] at he
    rw [val,←mul_div_assoc,div_le_iff₀ SpectralChen.Lanes.positive]
    linarith only [he]
namespace Scene
variable (d : Scene b N c ξ)
include d
set_option maxHeartbeats 5000000 in
lemma foundation (G : GRH) (e : Entry r z) (hl : r.left ≤ log N) (hu : log N ≤ (r.hi:ℝ)/128)
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.4 ≤ val z.W) :
    PriceInput c N (P ξ) ξ r.time z.H (val z.W) (z.G/z.d) 0.1 (mainFee b) := by
  have hL := d.large
  have hξ : 9.875 ≤ ξ := by linarith [d.early]
  have ht : r.time ≤ log N / 2 := by rw [r.time_eq]; gcongr
  apply PriceInput.of_grh G.complete (by linarith) (d.top.le.trans (hu.trans e.hi))
    d.top.ge ht (cut_big hξ) (by linarith [d.late,d.floor])
    (fun p hp => ((Grid.mem_P_seven hξ).mp hp).2.2)
    ((d.short_mass G).trans hS) d.width _ _ _ _ (by norm_num) (by cases b <;> norm_num [mainFee])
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
    (d : Scene b N c ((t:ℝ)/z.K))
    (hy : c.Y = (r.iy:ℝ)/128) (hS : 1.4 ≤ val z.W) (hpay : Adequate b N z) :
    Cell.tTripleWeight N c.z c.y / B .first N c.z ≤
      ratioFee b*(mainFee b)*c.Z/((t:ℝ)/z.K)*(1+val (tr z (r.k z) t)) := by
  have hξ : 17 ≤ (t:ℝ)/z.K := d.above
  have hx : 9.875 ≤ (t:ℝ)/z.K := by linarith only [hξ]
  have h := d.input G
  have p := d.foundation G e hl hu hy hS
  obtain ⟨u,hr,hM⟩ := hpay d p.height
  have h₀ : Covers (tReflectedSample c N (P ((t:ℝ)/z.K)) 1 (scaler b N c)) ((mainFee b)/0.2814)
      r.time (1/z.K) (outerList ((t:ℝ)/z.K)) opening (view z.n 1.007 (z.initial true)) :=
    cut_reflected_head h p (by linarith only [d.large]) hr e.hm hM (SpectralChen.Lanes.split hx)
      (z.reflected_receipt hv (OpeningGroup.tables hi) (OpeningGroup.head_ok hi true).1)
  have ht : r.time ≤ z.H/2 := by rw [r.time_eq]; linarith only [e.hi,hu,hl]
  have htrans := SpectralChen.Lanes.transfer (ref := true) G hv hi hd hx (r:=t) rfl ht
    ha hle hp (div_pos (mainFee_pos b) (by norm_num) : (0:ℝ) < (mainFee b)/0.2814) h₀ h.finite_product_cap.cap_bound
  have h₁ := h.cut_triple_bound hn (by linarith only [d.large]) d.top.ge (by linarith only [d.late] : (t:ℝ)/z.K ≤ 0.2 * log N)
    (fun p hp => ((Grid.mem_P_seven hx).mp hp).2.2) htrans (r.k_fit e.hk)
  rw [result,view_at _ _ hk] at h₁
  rw [tr,fetch_lane]
  apply h₁.trans
  cases b
  · exact S09.scale11_ratio G c (by linarith only [d.large,d.start]) hξ
      (mainFee_pos false).le (val_nonneg _) N
  · exact S09.scale13_ratio1335 G c (by linarith only [d.high rfl,d.start]) hξ
      (mainFee_pos true).le (val_nonneg _) N
end SignedReflection.Reciprocal.S09.Inset
end
end
end
namespace SignedReflection.Reciprocal.S09
namespace Inset
open SpectralChen.Lanes SpectralChen.Resolvent SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos B B_pos)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open Real Targets SpectralChen.Intervals
open scoped Classical
variable {r : Row} {z : OpeningGroup} {N t : ℕ} {ξ : ℝ} {c : Cell}
section
def limitCost (strong : Bool) : ℕ := if strong then 9933900 else 9999800
def paid (D X A Z K T : ℕ) (strong : Bool) : Bool :=
  decide (10000000*(2*D*S+X)*(1000*128*T) + 2*ratioCode strong*mCode strong*S*Z*K*(S+A)
      ≤ 2*limitCost strong*S^2*(1000*128*T))
theorem cost {D X A Z K T : ℕ} {b : Bool} (_hk : 0 < K) (ht : 0 < T)
    (hb : paid D X A Z K T b = true) :
    val D + units X / 2 +
      ratioFee b*mainFee b*((Z:ℝ)/128)/((T:ℝ)/K)*(1+val A) ≤
      (limitCost b:ℝ)/10000000 := by
  rw [paid, decide_eq_true_eq] at hb
  have hc : (10000000:ℝ)*(2*D*S+X)*(1000*128*T) + 2*(ratioCode b:ℝ)*mCode b*S*Z*K*((S:ℝ)+A)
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
    (h : (1-(limitCost b:ℝ)/10000000 - 0.00000113)*B .first N c.z ≤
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
lemma height_upper (h : 0 < z.H) : height z ≤ 6*z.H := by
  unfold height; omega
lemma height_lower (z : OpeningGroup) : 2.4125 * (z.H:ℝ) + 2.3 ≤ height z := by
  have he : 193*z.H+184 ≤ 80*height z := by unfold height;omega
  have hh : 193*(z.H:ℝ)+184 ≤ 80*height z := by exact_mod_cast he
  linarith only [hh]
def accepts (z : OpeningGroup) (L R : ℕ) :=
  decide (z.K ∣ 32 ∧ 14*S ≤ 10*z.W ∧ 0 < z.H) &&
  z.valid && z.certificate && TFlex.verified z (height z) &&
  TFlex.accept z (height z) (depth z) L && accept z true (depth z) R
def shape (b : Bool) (z : OpeningGroup) (r : Row) (t L R : ℕ) :=
  decide (r.lower z ≤ L ∧ t ≤ R ∧ r.lower z < r.upper z ∧ r.k z < z.n ∧
      0 < t ∧ 124*128 ≤ r.lo ∧ r.hi ≤ 162*128 ∧ 89*r.hi ≤ 1000*r.iz ∧ 100*r.iz ≤ 9*r.lo ∧
      r.hi+6 ≤ 3*r.iy ∧ 20*r.iy ≤ 7*r.lo ∧ 63*r.hi*z.K ≤ 500*128*t ∧ 5*128*t ≤ r.lo*z.K ∧
      17*z.K ≤ t ∧ (b = false → r.hi ≤ 135*128) ∧ (b = true → 150*128 ≤ r.lo))
def receipt (z : OpeningGroup) (r : Row) (t : ℕ) (b : Bool) :=
  paid (TFlex.minus r z (height z)) (TFlex.debit r z (height z)) (tr z (r.k z) t) r.iz z.K t b
def rowCheck (z : OpeningGroup) (L R : ℕ) (b : Bool) (it : Item) :=
  chkAux it.1 z && Inset.shape b z it.1 it.2 L R &&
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
  chkAux r z && Inset.shape b z r t L R &&
  pays (Grid.extra z.K (r.lower z)) && pays (Grid.extra z.K t) &&
  antiCheck z.n a && paid (fetch a.d (r.k z))
    (charge z.K a.u (r.k z) (r.lower z) (r.upper z)) (fetch d.u (r.k z)) r.iz z.K t b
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
    (hs : decide (z.K ∣ 32 ∧ 14*S ≤ 10*z.W ∧ 0 < z.H) = true)
    (hv : z.valid = true) (hc : z.certificate = true) (hc' : TFlex.verified z (height z) = true)
    (hr : reaches (128*z.H) (128*z.lo) xs = true) : validBook z L R b xs = true := by
  simp only [validBook,accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hs,hv⟩,hc⟩,hc'⟩,hp.guard⟩,hq.guard⟩,hr⟩,f⟩
end
end
end Inset
namespace Ratio
section
open Real Targets Finset Clock SpectralChen.Intervals.Rows.Ordered SpectralChen.Resolvent
variable {x y : ℝ}
lemma cut_base : 9.85214 ≤ Grid.base := by
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<2^199/18999^14)
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at h
  unfold Grid.base
  push_cast at h
  linarith only [h,log_two_gt_d9]
set_option maxHeartbeats 5000000 in
lemma cut_segment (hx : 9.875 ≤ x) (hu : x ≤ Grid.stop) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 18999 < p ∧ (p:ℝ) ≤ exp x) :
    0.998834*Grid.base ≤ x*W s := by
  have hb := Grid.base_pos
  have hx' : 0 < x := by linarith
  have hx₀ : Grid.base ≤ x := by linarith [Grid.base_bounds.2]
  have hx₁ : x ≤ log (↑(439999:ℕ):ℝ) := by simpa only [Nat.cast_ofNat,Grid.stop] using hu
  have h₁ := Grid.finish.uniform Grid.base x le_rfl hx₀ hx₁ s (by
    rw [Grid.base,exp_log (by norm_num)]
    exact fun p hp => ⟨(hs p hp).1,by exact_mod_cast (hs p hp).2.1,(hs p hp).2.2⟩)
  have h₂ : (18999:ℝ) ≤ exp x := (log_le_iff_le_exp (by norm_num)).mp hx₀
  have ht := double_tail (by norm_num : (2:ℝ)<18999) h₂ s (fun p hp =>
    ⟨by exact_mod_cast (hs p hp).2.1.le,(hs p hp).2.2⟩)
  rw [sum_sub_distrib] at ht
  have h₃ : ∀ p ∈ s, 3 ≤ p := fun p hp => by have := (hs p hp).2.1; omega
  have h₄ : exp (-0.001166)*Grid.base ≤ x*W s := by
    apply (log_le_log_iff (by positivity) (mul_pos hx' (W_pos h₃))).mp
    rw [log_mul (exp_pos _).ne' hb.ne',log_exp,log_mul hx'.ne' (W_pos h₃).ne']
    linarith only [ht,h₁,log_W s h₃,show 0 ≤ 1/exp x by positivity,
      show 0 ≤ 1/(exp x-1) by apply div_nonneg zero_le_one; linarith]
  exact (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp (-0.001166)] : 0.998834 ≤ exp (-0.001166)) hb.le).trans h₄
set_option maxHeartbeats 5000000 in
theorem cut_value_lower (hx : 9.875 ≤ x) (hu : x ≤ Grid.stop) :
    0.740017 ≤ value x := by
  let s := (P x ++ seven).toFinset
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp x :=
    (Grid.mem_P_seven hx).mp (List.mem_toFinset.mp hp)
  let a := s.filter (fun p => p ≤ 18999)
  let b := s.filter (fun p => ¬p ≤ 18999)
  have h₁ := Grid.small_lower a (fun p hp => by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1,(hs p h).2.1,h'⟩)
  have h₂ := cut_segment hx hu b (fun p hp => by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(hs p h).1,by omega,(hs p h).2.2⟩)
  have he : W a * W b = W s := prod_filter_mul_prod_filter_not _ _ _
  rw [value,v_eq_W]
  change 0.740017 ≤ x*W s
  rw [←he]
  have h₃ := mul_le_mul h₁ h₂ (by linarith only [cut_base]) (by linarith only [h₁])
  linarith only [h₃,cut_base]
lemma cut_anchor : value Anchor.U ≤ 0.7413 := by
  have hu : 9.875 ≤ Anchor.U := by linarith only [Anchor.bounds.1]
  have hs (p : ℕ) : p ∈ (P Anchor.U ++ seven).toFinset ↔
      p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp Anchor.U :=
    List.mem_toFinset.trans (Grid.mem_P_seven hu)
  rw [value,v_eq_W]
  refine Anchor.upper _ (fun p hp => ((hs p).mp hp).2.1) ?_
  intro p hp hp₁ hp₂
  refine (hs p).mpr ⟨hp,hp₁,?_⟩
  rw [Anchor.U,exp_log (by norm_num)]
  exact_mod_cast hp₂
lemma cut_anchor_sqrt : ((1024:ℕ):ℝ) ≤ exp (Anchor.U/2) := by
  rw [←sqrt_exp,Anchor.U,exp_log (by norm_num),le_sqrt (by positivity) (by positivity)]
  norm_num
end
namespace Cut
open Real Targets Finset SpectralChen.Intervals.Rows.Ordered
open scoped ArithmeticFunction
variable {t l m p k : ℕ}
def scale : ℕ := 10^12
def lower (t p : ℕ) := if p ≤ t then max (t^2) (p^3) else p^2
def den (t p : ℕ) := 2*(p-1)*lower t p
def passes (p : ℕ) : Bool :=
  if p ≤ 31 then decide (Nat.Prime p)
  else decide (HMod.hMod p 2 ≠ 0 ∧ HMod.hMod p 3 ≠ 0 ∧ HMod.hMod p 5 ≠ 0 ∧ HMod.hMod p 7 ≠ 0 ∧ HMod.hMod p 11 ≠ 0 ∧
    HMod.hMod p 13 ≠ 0 ∧ HMod.hMod p 17 ≠ 0 ∧ HMod.hMod p 19 ≠ 0 ∧ HMod.hMod p 23 ≠ 0 ∧ HMod.hMod p 29 ≠ 0 ∧ HMod.hMod p 31 ≠ 0)
def upper (t p : ℕ) := if passes p then p*scale / den t p+1 else 0
def cumulative (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => cumulative t k + upper t (k+2)
set_option maxHeartbeats 5000000 in
lemma pass_prime (hp : p.Prime) : passes p = true := by
  unfold passes
  split
  · exact decide_eq_true hp
  · rename_i h
    have h' (r : ℕ) (hr : 2 ≤ r) (hu : r ≤ 31) : HMod.hMod p r ≠ 0 := by
      intro hn
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hn) with h₁|h₁ <;> omega
    apply decide_eq_true
    exact ⟨h' 2 (by decide) (by decide), h' 3 (by decide) (by decide),
      h' 5 (by decide) (by decide),h' 7 (by decide) (by decide),
      h' 11 (by decide) (by decide),h' 13 (by decide) (by decide),
      h' 17 (by decide) (by decide),h' 19 (by decide) (by decide),
      h' 23 (by decide) (by decide),h' 29 (by decide) (by decide),
      h' 31 (by decide) (by decide)⟩
lemma lower_pow (hl : t^2 ≤ l) (hp : p.Prime) (h : k ≥ 2) (he : l < p^k) :
    lower t p ≤ p^k := by
  unfold lower
  split
  · rename_i hv
    have hk : 3 ≤ k := by
      by_contra! hb
      have : k = 2 := by omega
      subst k
      exact he.not_ge ((Nat.pow_le_pow_left hv 2).trans hl)
    exact max_le (hl.trans he.le) (pow_le_pow_right₀ hp.one_lt.le hk)
  · exact pow_le_pow_right₀ hp.one_lt.le h
set_option maxHeartbeats 5000000 in
lemma major (hl : t^2 ≤ l) :
    charge l m p ≤ (upper t p:ℝ)/scale := by
  classical
  by_cases hp : p.Prime
  · have ha : 0 < lower t p := by
      have hp' := hp.pos
      unfold lower
      split
      · exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
      · positivity
    have hD : 0 < den t p := by
      have hp' : 0 < p-1 := by have := hp.one_lt; omega
      unfold den
      positivity
    have hr : p*scale ≤ upper t p * den t p := by
      rw [mul_comm (upper t p),upper,ite_eq_left (pass_prime hp),Nat.mul_succ]
      have := Nat.div_add_mod (p*scale) (den t p)
      have := Nat.mod_lt (p*scale) hD
      omega
    rw [charge,ite_eq_left hp]
    apply (Anchor.geom hp.two_le ha (powers l m p) (fun n hn => by
      obtain ⟨h,h'⟩ := mem_filter.mp hn
      obtain ⟨k,hk,rfl⟩ := h'
      exact ⟨lower_pow hl hp hk (mem_Ioc.mp h).1,k,hk,rfl⟩)).trans
    rw [show (2:ℝ)*(p-1)*lower t p = (den t p:ℝ) by
      simp only [den,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_one,Nat.cast_ofNat],
      div_le_div_iff₀ (by positivity) (by unfold scale; positivity)]
    exact_mod_cast hr
  rw [charge,ite_eq_right hp]
  positivity
lemma cumulative_bound (hl : t^2 ≤ l) (k : ℕ) :
    ∑ p ∈ Ioc 1 (k+1), charge l m p ≤ (cumulative t k:ℝ)/scale := by
  induction k with
  | zero =>
    rw [show Ioc 1 (0+1:ℕ) = ∅ by decide]
    simp [cumulative]
  | succ k ih =>
    rw [sum_Ioc_succ_top (by omega : 1 ≤ k+1),cumulative,Nat.cast_add,add_div]
    exact add_le_add ih (major hl)
def bound (t : ℕ) := (cumulative t 4095:ℝ)/scale + 1/(4*(4096-1))
lemma total (ht : 80 ≤ t) (hl : t^2 ≤ l) (hm : l ≤ m) :
    ∑ p ∈ Ioc 1 m, charge l m p ≤ bound t := by
  have h : 4096 ≤ m := le_trans (by norm_num : 4096 ≤ (80:ℕ)^2)
    ((Nat.pow_le_pow_left ht 2).trans (hl.trans hm))
  rw [←sum_Ioc_consecutive _ (by decide : 1 ≤ 4096) h]
  refine add_le_add (cumulative_bound hl 4095) ?_
  simpa only [Nat.cast_ofNat] using tail_bound (l:=l) (by decide : 80 ≤ 4096) h
set_option maxHeartbeats 5000000 in
theorem weighted (ht : 80 ≤ t) (hl : t^2 ≤ l) (hm : l ≤ m) :
    (∑ n ∈ Ioc l m, F n * Λ n) ≤
      (∑ p ∈ (Ioc l m).filter Nat.Prime, 1/(p:ℝ)) + bound t := by
  have hl₀ : 2 ≤ l := (show 2 ≤ t by omega).trans ((Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) t).trans hl)
  have h := sum_le_sum (s:=Ioc l m) (fun n hn => one_power hl₀ hn)
  rw [sum_add_distrib,sum_comm (s:=Ioc l m) (t:=Ioc 1 m)] at h
  have he (p : ℕ) : (∑ n ∈ Ioc l m, if p.Prime then Anchor.bill p n else 0) = charge l m p := by
    by_cases hp : p.Prime
    · simp only [hp,ite_true,charge,fee,powers,sum_filter,Anchor.bill]
    · simp only [hp,ite_false,charge,sum_const_zero]
  simp_rw [he] at h
  rw [sum_filter]
  exact h.trans (add_le_add le_rfl (total ht hl hm))
def cost (z : ℝ) (t : ℕ) := (0.04*z+0.12)/t + 0.04*17/4800 + bound t
variable {x y z : ℝ}
set_option maxHeartbeats 5000000 in
theorem prime_interval (g : GRH) (hz : 9.875 ≤ z) (ht : 80 ≤ t) (he : (t:ℝ) ≤ exp (z/2))
    (hx : z ≤ x) (hy : 17 ≤ y) (hxy : x ≤ y) :
    log (y/x) - cost z t ≤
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
  have hw := weighted ht hs (Nat.floor_mono hxy')
  rw [abel_one hx₁ hxy'] at hw
  have hi := Anchor.integral_lower g hx₁ (by rw [log_exp]; linarith) hxy'
  rw [M,M,log_exp,log_exp,sqrt_exp,div_eq_mul_inv 0.12,←exp_neg,←neg_div] at hi
  have h₁ := (abs_le.mp (point_error g (show 9.7 ≤ x by linarith))).2
  have h₂ := (abs_le.mp (point_error g (show 9.7 ≤ y by linarith))).1
  have ht₀ : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  obtain ⟨h₃,h₄⟩ := decay ht₀ (by linarith : 2 ≤ z) he hx
  have h₅ := (decay (by norm_num : (0:ℝ)<4800) (by norm_num) root17 hy).1
  rw [cost,log_div hy₀.ne' hx₀.ne']
  simp only [div_eq_mul_inv _ (t:ℝ)] at h₃ h₄ ⊢
  linarith only [hw,hi,h₁,h₂,h₃,h₄,h₅]
open Clock SpectralChen.Resolvent
lemma forward (g : GRH) (hz : 9.875 ≤ z) (ht : 80 ≤ t) (he : (t:ℝ) ≤ exp (z/2))
    (hx : z ≤ x) (hy : 17 ≤ y) (hxy : x ≤ y) :
    log (value y) - log (value x) ≤ cost z t := by
  rw [log_diff_deep g (hz.trans hx) hxy]
  have h := prime_interval g hz ht he hx hy hxy
  have hw := log_W_upper (gap x y) (gap_ge_deep (hz.trans hx))
  unfold gap at hw ⊢
  linarith only [h,hw]
variable {ε : ℝ}
set_option maxHeartbeats 5000000 in
theorem ratio (g : GRH) (hz : 9.875 ≤ z) (ht : 80 ≤ t) (he : (t:ℝ) ≤ exp (z/2))
    (hx : z ≤ x) (hy : 17 ≤ y) (hl : 0.00031 ≤ ε) (hu : cost z t ≤ ε) :
    (1-ε)*value y ≤ value x := by
  have hx₀ := value_pos_deep g (hz.trans hx)
  have hy₀ := value_pos_deep g (show 9.875 ≤ y by linarith)
  have h : log (value y) - log (value x) ≤ ε := by
    rcases le_total x y with ho|ho
    · exact (forward g hz ht he hx hy ho).trans hu
    · exact (backward g hy ho).trans hl
  refine (mul_le_mul_of_nonneg_right (show 1-ε ≤ exp (-ε) by linarith [add_one_le_exp (-ε)])
    hy₀.le).trans ?_
  rw [←log_le_log_iff (mul_pos (exp_pos _) hy₀) hx₀,
    log_mul (exp_pos _).ne' hy₀.ne',log_exp]
  linarith only [h]
lemma cost_check {r : ℕ} (h : cumulative t 4095 ≤ r)
    (he : (0.04*z+0.12)/t + 0.04*17/4800 + ((r:ℝ)/scale + 1/(4*(4096-1))) ≤ ε) :
    cost z t ≤ ε := by
  exact le_trans (add_le_add le_rfl (add_le_add
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) le_rfl)) he
private lemma root_quotient {a b t : ℕ} {z : ℝ} (hz : z/2 = (a:ℝ)/b)
    (hb : 0 < b) (ht : 0 < t)
    (he : t*SpectralChen.Resolvent.Finite.prec ≤ SpectralChen.Resolvent.Finite.lower a b) :
    (t:ℝ) ≤ exp (z/2) := by
  rw [hz]
  exact (log_le_iff_le_exp (by positivity : 0 < (t:ℝ))).mp
    (SpectralChen.Resolvent.Finite.log_bound ht hb he)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem upper_cut (g : GRH) (hy : 17 ≤ y) :
    (1-0.000933)*value y ≤ 0.7413 := by
  apply le_trans _ cut_anchor
  apply ratio (z:=Anchor.U) (t:=1024) g (by linarith only [Anchor.bounds.1])
    (by decide) cut_anchor_sqrt le_rfl hy (by norm_num)
  apply cost_check (r:=71284000) (by decide +kernel)
  unfold scale
  push_cast
  linarith only [Anchor.bounds.2]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem ratio12 (g : GRH) (hx : 12 ≤ x) (hy : 17 ≤ y) :
    (1-0.001934)*value y ≤ value x := by
  apply ratio (z:=12) (t:=403) g (by norm_num) (by decide) _ hx hy (by norm_num)
  · exact cost_check (r:=241691000) (by decide +kernel) (by norm_num [scale])
  · exact root_quotient (a:=120) (b:=20) (by norm_num)
      (by decide) (by decide) (by decide +kernel)
theorem ratio_low (g : GRH) (hx : 9.875 ≤ x) (hy : 17 ≤ y) :
    (1-0.002663)*value y ≤ value x := by
  rcases le_total x Grid.stop with hu|hu
  · linarith only [cut_value_lower hx hu,upper_cut g hy]
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (1-0.002663:ℝ) ≤ 1-0.001934)
    (value_pos_deep g (show 9.875 ≤ y by linarith)).le) (ratio12 g (Grid.stop_bounds.1.trans hu) hy)
end Cut
end Ratio
end SignedReflection.Reciprocal.S09
namespace ChenTent
namespace Cut
open ChenTent.Medium (num edge start finish)
open Real Finset SignedReflection.Targets
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SignedReflection.Reciprocal.Window.Fast (D D_pos up up_bound logval logval_bound)
open scoped Classical
variable {N i j q r s H P : ℕ} {L : ℝ}
section
def cert (H P R : ℕ) : Bool :=
  fits H P && decide (R*H*D^2 ≤ ((List.range 6).map (cost H)).sum)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert38 : cert 38 549374 13307 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert39 : cert 39 549711 13309 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert40 : cert 40 550031 13312 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert42 : cert 42 550625 13316 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert46 : cert 46 551659 13323 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert47 : cert 47 551890 13324 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert48 : cert 48 552111 13326 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem cert50 : cert 50 552527 13329 = true := by decide +kernel
end
section
variable {R : ℕ}
lemma edge6 : edge L 6 = 0.091*L := by
  norm_num [edge,num]; ring
def room (L : ℝ) (S : Finset ℕ) (i : ℕ) :=
  log (edge L i/(0.091*L)) + 0.002 - mass L S i
set_option maxHeartbeats 5000000 in
theorem delta6 (H : ℕ) (hL : 111 ≤ L) (i : ℕ) :
    rate H i * (log (edge L (i+1)/(0.091*L)) - log (edge L i/(0.091*L))) ≤ charge H i := by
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
    (logval_bound (by unfold num; omega) (by unfold num; omega)) (rate_pos H i))
  rw [rate,div_mul_div_comm,charge,cost,Nat.cast_mul,pow_two,mul_assoc ((H:ℝ)*1000000)]
variable {S : Finset ℕ}
set_option maxHeartbeats 5000000 in
lemma edge_pos (g : GRH) (hL : 111 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.091*L < log p)
    (i : ℕ) (hi : 6 ≤ i) : 0 ≤ room L S i := by
  have h₀ : 0 < L := by linarith
  have hu : 9.875 ≤ 0.091*L := by linarith
  have hv : 0.091*L ≤ edge L i := by
    rw [← edge6]
    exact monotone_nat_of_le_succ (fun k => inc k hL) hi
  have hh := SignedReflection.Reciprocal.S09.t2_grid g hu hv (under L S i)
    (fun p hp => by
      obtain ⟨hm,hu⟩ := mem_filter.mp hp
      obtain ⟨hpr,hp'⟩ := hs p hm
      have h₁ : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
      exact ⟨hpr,(le_log_iff_exp_le h₁).mp hp'.le,(log_le_iff_le_exp h₁).mp hu⟩)
  unfold room mass
  linarith only [hh]
variable {w : ℕ → ℝ}
set_option maxHeartbeats 5000000 in
lemma edge_step (hw : Local L S w H) (hf : fits H P = true) (g : GRH)
    (hL : 111 ≤ L) (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.091*L < log p)
    (k : ℕ) (ha : 6 ≤ k) (hk : k ≤ 733) :
    target w L S k + rate H k * room L S k + ∑ i ∈ range 6, charge H i ≤
      rate H 0 * 0.002 + ∑ i ∈ range k, charge H i := by
  induction k, ha using Nat.le_induction with
  | base =>
    have he : under L S 6 = ∅ := by
      rw [under,edge6]
      exact filter_eq_empty_iff.mpr fun p hp => (hs p hp).2.not_ge
    have hh : 0.091 * L ≠ 0 := by linarith
    have hr : rate H 6 ≤ rate H 0 :=
      (rates (i:=5) hf (by decide)).trans ((rates (i:=4) hf (by decide)).trans
        ((rates (i:=3) hf (by decide)).trans ((rates (i:=2) hf (by decide)).trans
          ((rates (i:=1) hf (by decide)).trans (rates (i:=0) hf (by decide))))))
    simp only [target,room,mass,he,sum_empty,edge6,div_self hh,log_one,zero_add,sub_zero]
    exact add_le_add (mul_le_mul_of_nonneg_right hr (by norm_num)) le_rfl
  | succ k ha ih =>
    have hi : k < 733 := hk
    have h₀ := mul_le_mul_of_nonneg_right (rates hf hi) (edge_pos g hL hs (k+1) (by omega))
    apply le_trans (add_le_add (add_le_add le_rfl h₀) le_rfl)
    conv_rhs => rw [sum_range_succ]
    have h₁ := ih hi.le
    unfold room at h₁ ⊢
    linarith only [h₁,box_sum hw hL hi,delta6 H hL k]
set_option maxHeartbeats 5000000 in
theorem edge_grid (hw : Local L S w H) (hf : cert H P R = true) (hh : 0 < H)
    (g : GRH) (hL : 111 ≤ L)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 0.091*L < log p ∧ log p ≤ L/3) :
    ∑ q ∈ S, w q ≤ ((P:ℝ)-R)/1000000 := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at hf
  have hr : ∀ p ∈ S, Nat.Prime p ∧ 0.091*L < log p :=
    fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩
  have htt : under L S 733 = S := by
    rw [under,finish]
    exact filter_true_of_mem fun p hp => (hs p hp).2.2
  have hm := (edge_step hw hf.1 g hL hr 733 (by decide) le_rfl).trans (price hf.1 hh)
  have h := mul_nonneg (rate_pos H 733) (edge_pos g hL hr 733 (by decide))
  have hb : (R:ℝ)/1000000 ≤ ∑ i ∈ range 6, charge H i := by
    rw [show ∑ i ∈ range 6, charge H i =
        (((List.range 6).map (cost H)).sum:ℝ) / ((H:ℝ)*1000000*D^2) from
      Medium.eq_cost_any (cost H) _ _]
    apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr hf.2) (by positivity))
    push_cast
    have hD := D_pos
    exact le_of_eq (by field_simp)
  rw [target,htt] at hm
  linarith only [hm,h,hb]
end
end Cut
namespace Late.Edge
section
open ChenTent.Cut (unit edge_grid cert box fee Local fits)
open ChenTent.Late.Cut (per_prime)
open ChenTent.Late.Core (A)
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SignedReflection.Reciprocal.Main (B scale scale_eq scale_pos)
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N q r s : ℕ}
theorem short_interval (d : Cell) (hb : d.b = log N)
    (hz : 0.091 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y)
    (hq : q ∈ d.short N) :
    Nat.Prime q ∧ 0.091*log N < log q ∧ log q ≤ log N/3 := by
  rw [short,Q] at hq
  obtain ⟨hr,hpr,hz',-⟩ := mem_filter.mp hq
  have hq₀ : (0:ℝ)<q := by exact_mod_cast hpr.pos
  have hu := (log_le_iff_le_exp hq₀).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))).trans
      (Nat.floor_le (exp_pos _).le))
  exact ⟨hpr,hz.trans_lt ((lt_log_iff_exp_lt hq₀).mpr hz'),by linarith only [hu,hb,hy]⟩
set_option maxHeartbeats 5000000 in
theorem cell_main {H P R : ℕ} (hr : cert H P R = true) (hh : 0 < H)
    (hmax : log N/3 ≤ H) (g : GRH) (hL : 111 ≤ log N) (hU : log N ≤ 180) (d : Cell) (hb : d.b = log N)
    (hz : 0.091 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * (((P:ℝ)-R)/2000000) := by
  have hn : 0 < N := by have := Core.Chord.large_nat (N:=N) (by linarith only [hL]); omega
  have hf : fits H P = true := (Bool.and_eq_true _ _ |>.mp hr).1
  have hs : ∀ p ∈ d.long, Nat.Prime p ∧ A (log N) < log p := by
    intro p hp
    obtain ⟨_,hpr,hlo,-⟩ := mem_filter.mp hp
    exact ⟨hpr,hy.trans_lt hlo⟩
  have hy' : log N/3 ≤ d.Y := by linarith only [hy,d.hpos]
  have hshort : ∀ q ∈ d.short N, Nat.Prime q ∧ 0.091*log N < log q ∧ log q ≤ log N/3 :=
    fun _ hq => short_interval d hb hz hy' hq
  let w := fun q => log N / 4 * longMass d N q / ((N:ℝ)/12)
  have hN : (0:ℝ) < N := by positivity
  have hw : Local (log N) (d.short N) w H := by
    intro q hq i hi hlu hhu
    have ha : 36 ≤ log N / 3 := by linarith
    obtain ⟨hk,hk',-⟩ := fee hf hi ha hmax
    obtain ⟨hc,hw⟩ := box hf ha hmax hi hlu hhu
    unfold w
    rw [div_le_iff₀ (by positivity),mul_comm _ ((N:ℝ)/12)]
    exact (ChenTent.Late.Cut.per_prime g hn hL hU (hshort q hq).1 (hshort q hq).2.2 hk hk' hc d hs).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have h₁ := edge_grid hw hr hh g hL hshort
  have he : d.tL N (fun _ => 1) = ∑ q ∈ d.short N, log N / 4 * longMass d N q := by
    rw [tL_eq,hb,mul_sum]
    simp only [longMass,Nat.cast_mul,mul_one]
  unfold w at h₁
  rw [←sum_div,div_le_iff₀ (by positivity),←he] at h₁
  linarith only [h₁]
end
section
open Real Finset SignedReflection.Targets SignedReflection.Reciprocal
open SpectralChen.Intervals.Rows.Ordered SpectralChen.Intervals.Rows.Ordered.Cell
variable {N H : ℕ}
def priceCode (H : ℕ) : ℕ :=
  if H ≤ 114 then 26804 else
  if H ≤ 117 then 26821 else
  if H ≤ 120 then 26836 else
  if H ≤ 126 then 26866 else
  if H ≤ 138 then 26917 else
  if H ≤ 141 then 26929 else
  if H ≤ 144 then 26940 else
  26960
def feeAt (H : ℕ) : ℝ := priceCode H / 100000
lemma feeAt_pos (H : ℕ) : 0.20 ≤ feeAt H := by
  unfold feeAt priceCode
  split_ifs <;> norm_num
set_option maxHeartbeats 5000000 in
lemma edge_price (g : GRH) (hL : 111 ≤ log N) (hU : log N ≤ 150) (h : log N ≤ H)
    (d : Cell) (hb : d.b = log N) (hz : 0.091 * log N ≤ d.Z) (hy : log N/3 ≤ d.Y-d.h) :
    d.tL N (fun _ => 1) ≤ (N:ℝ)/6 * feeAt H := by
  have hu : log N ≤ 180 := by linarith
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  unfold feeAt priceCode
  split_ifs with h114 h117 h120 h126 h138 h141 h144
  · have hx : (H:ℝ) ≤ 114 := by exact_mod_cast h114
    have hm := cell_main ChenTent.Cut.cert38 (by decide)
      (by push_cast; linarith : log N/3 ≤ (38:ℕ)) g hL hu d hb hz hy
    push_cast at hm ⊢
    linarith only [hm,hn]
  · have hx : (H:ℝ) ≤ 117 := by exact_mod_cast h117
    have hm := cell_main ChenTent.Cut.cert39 (by decide)
      (by push_cast; linarith : log N/3 ≤ (39:ℕ)) g hL hu d hb hz hy
    push_cast at hm ⊢
    linarith only [hm,hn]
  · have hx : (H:ℝ) ≤ 120 := by exact_mod_cast h120
    have hm := cell_main ChenTent.Cut.cert40 (by decide)
      (by push_cast; linarith : log N/3 ≤ (40:ℕ)) g hL hu d hb hz hy
    push_cast at hm ⊢
    linarith only [hm,hn]
  · have hx : (H:ℝ) ≤ 126 := by exact_mod_cast h126
    have hm := cell_main ChenTent.Cut.cert42 (by decide)
      (by push_cast; linarith : log N/3 ≤ (42:ℕ)) g hL hu d hb hz hy
    push_cast at hm ⊢
    linarith only [hm,hn]
  · have hx : (H:ℝ) ≤ 138 := by exact_mod_cast h138
    have hm := cell_main ChenTent.Cut.cert46 (by decide)
      (by push_cast; linarith : log N/3 ≤ (46:ℕ)) g hL hu d hb hz hy
    push_cast at hm ⊢
    linarith only [hm,hn]
  · have hx : (H:ℝ) ≤ 141 := by exact_mod_cast h141
    have hm := cell_main ChenTent.Cut.cert47 (by decide)
      (by push_cast; linarith : log N/3 ≤ (47:ℕ)) g hL hu d hb hz hy
    push_cast at hm ⊢
    linarith only [hm,hn]
  · have hx : (H:ℝ) ≤ 144 := by exact_mod_cast h144
    have hm := cell_main ChenTent.Cut.cert48 (by decide)
      (by push_cast; linarith : log N/3 ≤ (48:ℕ)) g hL hu d hb hz hy
    push_cast at hm ⊢
    linarith only [hm,hn]
  · have hm := cell_main ChenTent.Cut.cert50 (by decide)
      (by push_cast; linarith : log N/3 ≤ (50:ℕ)) g hL hu d hb hz hy
    push_cast at hm ⊢
    linarith only [hm,hn]
end
end Late.Edge
end ChenTent
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Ordered.Cell (prod)
open SpectralChen.Intervals.Rows (V)
open Finset Real
set_option maxHeartbeats 5000000 in
private theorem product_lower_cut {S : Finset ℕ} {r : ℝ} (hr : 1 ≤ r)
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
theorem omitted_product_cut {m : ℕ} {S : Finset ℕ} {Z r s : ℝ}
    (hz : 9.875 ≤ Z) (hr : 1 ≤ r) (he : r+1 ≤ exp Z) (hs : 0 ≤ s) (hpay : 1 ≤ s*(1-17/r)) (hm : 0 < m) (hb : (m:ℝ) ≤ exp (17*Z))
    (hp : ∀ p ∈ S, p.Prime ∧ p ∣ m ∧ exp Z < (p:ℝ)) :
    1 ≤ s * ∏ p ∈ S, (1-g p) := by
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
  refine hpay.trans (mul_le_mul_of_nonneg_left (le_trans ?_
    (product_lower_cut hr (fun p h => he.trans (hp p h).2.2.le))) hs)
  exact sub_le_sub_left (div_le_div_of_nonneg_right hcard (by linarith)) _
set_option maxHeartbeats 5000000 in
theorem reflected_survival_cut {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 9.875 ≤ c.Z)
    {r s : ℝ} (hr₀ : 1 ≤ r) (he₀ : r+1 ≤ exp c.Z) (hs₀ : 0 ≤ s) (hpay : 1 ≤ s*(1-17/r))
    (hb : 2*(c.b-c.Y) ≤ 17*c.Z) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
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
    have hx : ((N*a.1:ℕ):ℝ) ≤ exp (17*c.Z) := by
      rw [Nat.cast_mul]
      apply (mul_le_mul hn hh (by positivity) (exp_pos _).le).trans
      rw [←exp_add,exp_le_exp]
      linarith
    apply omitted_product_cut hz hr₀ he₀ hs₀ hpay (Nat.mul_pos hN (mem_filter.mp hq).2.1.pos) hx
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
theorem reflected_survivalLow {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 9.875 ≤ c.Z)
    (hb : 2*(c.b-c.Y) ≤ 17*c.Z) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ)
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (1.00090 * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
  have hx : 19400+1 ≤ exp c.Z := by
    have h := log_bound (a:=9875) (b:=1000) (x:=19401) (by decide) (by decide) (by decide +kernel)
    have hl := (log_le_iff_le_exp (by positivity : (0:ℝ)<(19401:ℕ))).mp h
    norm_num at hl
    exact le_trans (by norm_num : (19400:ℝ)+1 ≤ 19401)
      (hl.trans (exp_le_exp.mpr (by linarith only [hz])))
  exact reflected_survival_cut hl (by linarith only [hz]) (r:=19400) (s:=1.00090)
    (by norm_num) hx (by norm_num) (by norm_num) hb hlo hhi hcut hwidth hP hQ hbig hsmall a ha hu
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem reflected_survival105 {c : Cell} {N : ℕ} {P Q : List ℕ}
    {ξ : ℝ} (hl : log N ≤ c.b) (hz : 10.5 ≤ c.Z)
    (hb : 2*(c.b-c.Y) ≤ 17*c.Z) (hlo : c.Z ≤ ξ) (hhi : ξ ≤ c.Y-c.h)
    (hcut : 2 ≤ c.z) (hwidth : c.Z ≤ c.Y-c.h)
    (hP : (P ++ seven).Nodup) (hQ : (Q ++ seven).Nodup)
    (hbig : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ exp ξ)
    (hsmall : ∀ p, p ∈ Q ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ c.z)
    (a : Cell.Triple) (ha : a ∈ c.sample N) (hu : prod a < N) :
    prob (N*prod a) (P ++ seven) ≤
      (1.00047 * V N c.z / v (Q ++ seven)) * v (P ++ seven) := by
  have hx : 36300+1 ≤ exp c.Z := by
    have h := log_bound (a:=10500) (b:=1000) (x:=36301) (by decide) (by decide) (by decide +kernel)
    have hl := (log_le_iff_le_exp (by positivity : (0:ℝ)<(36301:ℕ))).mp h
    norm_num at hl
    exact le_trans (by norm_num : (36300:ℝ)+1 ≤ 36301)
      (hl.trans (exp_le_exp.mpr (by linarith only [hz])))
  exact reflected_survival_cut hl (by linarith only [hz]) (r:=36300) (s:=1.00047)
    (by norm_num) hx (by norm_num) (by norm_num) hb hlo hhi hcut hwidth hP hQ hbig hsmall a ha hu
end SpectralChen.Resolvent.Finite
namespace SignedReflection.Reciprocal.S09
open SpectralChen.Resolvent SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows (V V_pos)
open SignedReflection.Reciprocal.Clock (P)
open Real Targets
variable {M ξ A : ℝ}
set_option maxHeartbeats 5000000 in
theorem scale_relative_cut_low (G : GRH) (c : Cell) (hz : 9.875 ≤ c.Z) (hx : 17 ≤ ξ)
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
def scaleLow (N : ℕ) (c : Cell) := 1.00090*V N c.z/v (P c.Z ++ seven)
lemma scaleLow_pos (G : GRH) (c : Cell) (hz : 9.875 ≤ c.Z) (N : ℕ) :
    1 ≤ scaleLow N c := by
  have hc : 9.875 ≤ c.Z := by linarith
  rw [scaleLow,le_div_iff₀ (vpos G hc),one_mul]
  have hh : v (P c.Z ++ seven) ≤ V N c.z := Grid.v_le_V hc N
  exact hh.trans (le_mul_of_one_le_left (V_pos N c.z).le (by norm_num))
theorem scaleLow_ratio (G : GRH) (c : Cell) (hz : 9.875 ≤ c.Z) (hx : 17 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) :
    scaleLow N c * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      1.00358*M*c.Z/ξ*(1+A) :=
  scale_relative_cut_low (a:=1.00090) (b:=1.00358) (e:=0.002663)
    G c (by linarith only [hz]) hx hm ha N (by norm_num) (by norm_num) (Ratio.Cut.ratio_low G (by linarith only [hz]) hx)
def scale105 (N : ℕ) (c : Cell) := 1.00047*V N c.z/v (P c.Z ++ seven)
lemma scale105_pos (G : GRH) (c : Cell) (hz : 10.5 ≤ c.Z) (N : ℕ) :
    1 ≤ scale105 N c := by
  have hc : 9.875 ≤ c.Z := by linarith
  rw [scale105,le_div_iff₀ (vpos G hc),one_mul]
  have hh : v (P c.Z ++ seven) ≤ V N c.z := Grid.v_le_V hc N
  exact hh.trans (le_mul_of_one_le_left (V_pos N c.z).le (by norm_num))
theorem scale105_ratio (G : GRH) (c : Cell) (hz : 10.5 ≤ c.Z) (hx : 17 ≤ ξ)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (N : ℕ) :
    scale105 N c * v (P ξ ++ seven) * M * (1+A) / V N c.z ≤
      1.00315*M*c.Z/ξ*(1+A) :=
  scale_relative_cut_low (a:=1.00047) (b:=1.00315) (e:=0.002663)
    G c (by linarith only [hz]) hx hm ha N (by norm_num) (by norm_num) (Ratio.Cut.ratio_low G (by linarith only [hz]) hx)
end SignedReflection.Reciprocal.S09
namespace SpectralChen.Resolvent.Finite
open SpectralChen.Intervals.Rows.Ordered
section
open SpectralChen.Intervals.Fourier (spacing)
open Real Finset SignedReflection.Targets SpectralChen.Intervals SmoothingLimit
variable {c : Cell} {N d : ℕ} {H S G m y M t ratio : ℝ}
def spacedCell (c : Cell) : Cell :=
  {c with Y := c.Y+1.609375, zy := by linarith only [c.zy]}
lemma spaced_coeff : exp 3.21875 ≤ 25 := by
  have he := log_le_log (by positivity : (0:ℝ) < 2^202)
    (by norm_num : (2:ℝ)^202 ≤ 5^87)
  rw [log_pow,log_pow] at he
  push_cast at he
  rw [show (25:ℝ) = 5^2 by norm_num,←log_le_log_iff (exp_pos _) (by positivity),
    log_exp,log_pow]
  push_cast
  linarith only [he,log_two_gt_d9]
lemma spaced_spacing (g : GRH) (hy : 28.75 ≤ c.b-2*c.Y) (hz : 6.25 ≤ c.Z) (N : ℕ) :
    spacing (c.short N) c.Q ≤ 2*exp ((spacedCell c).b-2*(spacedCell c).Y) := by
  apply le_trans (c.spacing_S08d g hy hz N)
  conv_lhs =>
    rw [show c.b-2*c.Y = 3.21875+((spacedCell c).b-2*(spacedCell c).Y) by
      simp only [spacedCell]
      ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_right spaced_coeff
    (exp_pos ((spacedCell c).b-2*(spacedCell c).Y)).le]
lemma spaced_large (hn : 0 < N) (hL : 42 ≤ log N) : 100000 ≤ N := by
  have hh : 100000 ≤ (N:ℝ) := by
    calc
      _ ≤ (2:ℝ)^17 := by norm_num
      _ ≤ (exp 1)^17 := pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _
      _ = _ := (exp_nat_mul 1 17).symm
      _ ≤ exp (log N) := exp_le_exp.mpr (by push_cast; linarith)
      _ = _ := exp_log (by positivity)
  exact_mod_cast hh
set_option maxHeartbeats 5000000 in
theorem Rate.spaced_wide_control (hr : Rate c H ratio) (g : GRH) (hy : 28.75 ≤ c.b-2*c.Y)
    (hZ : 6.25 ≤ c.Z) (hL : 42 ≤ log N) (hn : 0 < N) (hz : 2 ≤ c.z) {D : ℝ}
    (hD : 2 ≤ D) (hY : D ≤ exp (c.Y-c.h)) (hd : d ∣ Cell.P D) (hc : N.Coprime d)
    (hS : Fourier.mass (c.short N) ≤ S)
    (hH : c.b ≤ H) (hd' : log d ≤ H/2) :
    |c.tL N (Cell.residue N d) - c.tL N (Cell.reference d)| / ((N:ℝ)/6) ≤
      adjustKernel ratio (spacedCell c) N H S d := by
  have hN : 0 < (N:ℝ) := by positivity
  have hS' : 0 ≤ S := le_trans (by unfold Fourier.mass; positivity) hS
  have hb := c.bpos
  have hH' := hb.trans_le hH
  obtain ⟨J,B₁,C,hj,hb₁,ht,hLJ,hC,hprice⟩ := hr.cap d hd'
  have hm := c.tT8_T9_two (ChenTent.Late.band (spaced_large hn hL)) hn hz hD hY hd hc hj hb₁ ht hLJ hC
  have hcost : c.cost N d ≤ √S + √(2*exp ((spacedCell c).b-2*(spacedCell c).Y)/d) := by
    have ha := add_le_add hS (div_le_div_of_nonneg_right (spaced_spacing g hy hZ N)
      (by positivity : (0:ℝ) ≤ d))
    refine Real.sqrt_le_iff.mpr ⟨by positivity,ha.trans ?_⟩
    rw [add_sq,Real.sq_sqrt hS',Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ 2 * √S * √(2*exp ((spacedCell c).b-2*(spacedCell c).Y)/d) by positivity]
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
open Real Finset SignedStep SignedReflection.Targets
variable {c : Cell} {N : ℕ} {P I J A : List ℕ} {ξ t H S G m M w C key ratio m₀ G₀ : ℝ}
namespace MidInput
variable (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G₀ m₀ M)
include h r
set_option maxHeartbeats 5000000 in
theorem spaced_product_cost (g : GRH) (hy : 28.75 ≤ c.b-2*c.Y) (hZ : 6.25 ≤ c.Z)
    (haR : Rate c H ratio) (he : P ++ seven = J ++ I) (ha : A.Sublist J)
    (ht : log A.prod + log I.prod ≤ t) :
    ProductBound N (tReflection c N - tReflectedRef c N P) (A ++ I) (adjustKernel ratio (spacedCell c) N H S) := by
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
  exact haR.spaced_wide_control g hy hZ r.length h.positive h.cutoff r.upper (exp_le_exp.mpr r.width)
    hdiv hc r.short r.height hb
set_option maxHeartbeats 5000000 in
theorem spaced_update (g : GRH) (hy : 28.75 ≤ c.b-2*c.Y) (hZ : 6.25 ≤ c.Z) (hg : G ≤ G₀+3.21875)
    (haR : Rate c H ratio) (hm : 0 < m) (hM : ratio*m ≤ M) {U : Bounds} (he : P ++ seven = J ++ I)
    (hc : Covers (tReflectedSample c N P key C) (M/0.2814) t w J I U) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t w J I (reprice w H S G m I U) := by
  let V : Bounds := fun k =>
    let x := 2^I.length / v I * debit H S G m (k*w)
    (x,x)
  have hH := c.bpos.le.trans r.height
  have hi : I.Sublist (P ++ seven) := by rw [he]; exact List.sublist_append_right _ _
  have hv := (prob_range (N:=N) (h.nodup.sublist hi)
    (fun p hm => (h.primes p (hi.subset hm)).2)).2.2
  have hg' : G ≤ t-(spacedCell c).b+2*(spacedCell c).Y := by
    simp only [spacedCell]
    linarith only [hg,r.gap]
  have hp : ∀ (d : ℕ), 0 < d → ∀ k : ℕ, log I.prod ≤ k*w → k*w ≤ t - log d →
      1.00001 * 2 ^ I.length / v I * (d * adjustKernel ratio (spacedCell c) N H S d / M) ≤
        Min.min (V k).1 (V k).2 := by
    intro d hd k _ hk
    simp only [V,min_self]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (adjust_payment (S:=S) haR.pos h.positive hd hH r.time hm hM hg' hk)
      (by positivity : 0 ≤ 2^I.length / v I))
    exact le_of_eq (by ring)
  have hh := h.price (B:=V) (key:=key) r.length (fun _ => h.spaced_product_cost r g hy hZ haR he)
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
theorem spaced_reflected_head {c : Cell} {N : ℕ} {P : List ℕ} {ξ S G m M C key : ℝ}
    (h : MidInput c N P C M) (r : PriceInput c N P ξ t H S G₀ m₀ M)
    (g : GRH) (hy : 28.75 ≤ c.b-2*c.Y) (hZ : 6.25 ≤ c.Z) (hg : G ≤ G₀+3.21875)
    (haR : Rate c H ratio) (hm : 0 < m) (hM : ratio*m ≤ M)
    (he : P ++ seven = J ++ I)
    (hh : Head 1.007 w H (13*H) (productPrice w H S G m) I U) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t w J I U := by
  have hcap := h.finite_product_cap (key:=key)
  exact hh.covers hcap.coeff (r.time.trans (by linarith only [r.within,r.height]))
    he hcap.odd hcap.cap_bound (h.product_seed r.height) (fun he hc => h.spaced_update r g hy hZ hg haR hm hM he hc)
end
end SpectralChen.Resolvent.Finite
namespace SignedReflection.Reciprocal.S09
namespace Core.CoreExtend185
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨185,190,32,3041,2128701423870452,6305039478318696,7577,256,5328730941332315,2383783568⟩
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
def p352:CPX p:=by
 have h:=prep p320 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p384:CPX p:=by
 have h:=prep p352 32
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def p389:CPX p:=by
 have h:=prep p384 5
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
def q745:CPX q:=by
 have h:=prep q736 9
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 11 23680 0x3003780300376030037402803720200371028036f020036e020036d0200b6b018036a0200369
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 542 898 true block0 :=
  restart p352.ok q704.ok (by decide +kernel)
def block1:=openRows 5 24088 0x280b820300380030037e030037c030037a
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 542 898 true block1 :=
  restart p384.ok q736.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 542 898 true table = true :=
  (b0.join b1).entire p389.ok q745.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end Core.CoreExtend185
namespace Deep
namespace DeepExtend161
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨161,162,32,2593,1577385769486514,6305039478318696,6594,256,5328730941332315,16258418456⟩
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
def p309:CPX p:=by
 have h:=prep p288 21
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
def q599:CPX q:=by
 have h:=prep q576 23
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 12 20608 0x802f001002ef00802ef01002ee00802ee01002ed00802ed01002ec00802ec00802eb0080aeb00802eb
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 462 752 true block0 :=
  restart p288.ok q576.ok (by decide +kernel)
def table := block0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 462 752 true table = true :=
  b0.entire p309.ok q599.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end DeepExtend161
namespace DeepExtend162
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨162,165,32,2641,1577385769486514,6305039478318696,6635,256,5328730941332315,15007239357⟩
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
def p317:CPX p:=by
 have h:=prep p288 29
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
def q613:CPX q:=by
 have h:=prep q608 5
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 16 20736 0x1002f80100af701002f700802f601802f501002f500802f401002f400802f301002f300802f201002f200802f101002f100802f001002f0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 470 766 true block0 :=
  restart p288.ok q576.ok (by decide +kernel)
def block1:=openRows 7 20952 0x2002fe01802fd01802fc01802fb01802fa01002fa01802f9
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 470 766 true block1 :=
  restart p288.ok q608.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 470 766 true table = true :=
  (b0.join b1).entire p317.ok q613.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end DeepExtend162
end Deep
end SignedReflection.Reciprocal.S09
end
