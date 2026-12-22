import Conjectures.Goldbach.ZwsAllSpectral.High102P11

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- Central-window estimates adapted from Zhe Wei, Higgsinos/goldbach,
c8c2428650c432de7b09617d66e92834a3c541fa and 703156dfeb188208565562c46b77f446c3f0462a,
Apache-2.0. Grouped proofs and compact interval witnesses. -/
noncomputable section
namespace SpectralChen.Resolvent.Finite.Central3
section
open Lanes Real SignedReflection.Targets
open SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals SmoothingLimit
variable {z : OpeningGroup} {P J : List ℕ} {N : ℕ} {t key ξ C M : ℝ} {c : Cell}
set_option maxHeartbeats 5000000 in
theorem Plan.of_grh {H S G m : ℝ} (g : GRH) (grh : smoothlimit_grh)
    (hL : 42 ≤ log N) (hH : c.b ≤ H) (hw : log N ≤ c.b) (ht : t ≤ log N/2)
    (hD : 2 ≤ exp ξ) (hY : ξ ≤ c.Y-c.h)
    (hr : ∀ p ∈ P ++ seven, (p:ℝ) ≤ exp ξ)
    (hs : Fourier.mass (c.short N) ≤ S)
    (hh : c.h = 1/64) (hu : 33 ≤ c.lo) (hy : c.Y ≤ c.U) (hv : c.hi ≤ 1.74*c.lo)
    (hwide : 28.75 ≤ c.b-2*c.Y) (hZ : 6.25 ≤ c.Z)
    (hg : G ≤ t-c.b+2*c.Y+3.21875) (hm : 0 < m) (hM : m ≤ M) :
    Plan c N P ξ t H S G m M := by
  refine ⟨hL,hH,hw,ht,hD,hY,hr,hs,c.tent33_T5 grh hh hu hy hv,?_,hm,hM,?_,
    spaced_spacing g hwide hZ N⟩
  · simp only [spacedCell]
    linarith only [hg]
  · unfold Cell.z
    linarith only [hZ,add_one_le_exp c.Z]
private theorem plan_credit (H u : ℕ) : (H:ℝ) - 2*u ≤ ↑(H-2*u:ℕ) := by
  have hp : (H:ℝ) ≤ ↑(H-2*u:ℕ) + 2*u := by exact_mod_cast (show H ≤ H-2*u + 2*u by omega)
  linarith
set_option maxHeartbeats 5000000 in
theorem reflected_plan (hv : z.valid = true)
    (htab : checkTables z.K z.n = true) (h : verified z true = true)
    (hs : MidInput c N P C M)
    (r : Plan c N P ξ t z.H (val z.W) (z.G/z.d) (val z.m) M)
    (he : P ++ seven = J ++ opening) :
    Covers (tReflectedSample c N P key C) (M/0.2814) t (1/z.K) J opening
      (view z.n 1.007 (initial z true)) := by
  have hc := hs.finite_product_cap (key:=key)
  let ps := fun u : ℕ => productPrice (1/z.K) z.H ↑(z.H-2*u:ℕ)
    (val z.W) (z.G/z.d) (val z.m)
  have hp : Ready z true (fast z.K z.n) (slow z.K z.n) (tReflectedSample c N P key C)
      (M/0.2814) t 1.007 (13*z.H) (P ++ seven) ps := by
    refine ⟨hv,tables_spec htab,hc.coeff,by linarith only [r.time,r.within,r.height],hc.odd,
      hc.cap_bound,by norm_num,OpeningGroup.cap_le true,(z.seed_val true).symm.le,
      hs.product_seed r.height,?_,?_⟩
    · intro u
      obtain ⟨hm,hd,hW,hb,_⟩ := z.valid_spec hv
      have hW' : val z.W * (S:ℝ)^2 ≤ (z.a:ℝ)^2 := by
        have hw : (z.W:ℝ)*S ≤ (z.a:ℝ)^2 := by exact_mod_cast hW
        have := positive
        unfold val
        field_simp
        exact hw
      exact major_product _ _ _ hm le_rfl hW' hd le_rfl hb
    · intro K I A k he' ha hk u hu
      exact bound hs r he' ha hk (u:=↑(z.H-2*u:ℕ)) (by linarith only [hu,plan_credit z.H u])
  simp only [verified,Bool.and_eq_true] at h
  exact hp.replay_ok he h.1.1
end
section
open SignedReflection.Reciprocal.S09
open Lanes (val positive val_mono)
def chkAux (r : Row) (z : OpeningGroup) :=
  decide (r.hi ≤ 128*z.H ∧ z.d = 256 ∧
    z.G + 2*r.hi ≤ r.lo+4*r.iy ∧ z.m ≤ r.m ∧ r.s ≤ z.W ∧
    99*128 ≤ r.lo ∧ r.hi ≤ 4600*128 ∧ 1264 ≤ r.iz ∧ 10*r.iz ≤ r.lo ∧
    32*r.hi ≤ 100*r.iy ∧ 2*(r.iy+r.iz) ≤ r.lo ∧ 0 < z.m ∧ 0 < z.K ∧
    (r.lo*z.K/256)*256 = r.lo*z.K ∧
    (r.iy*z.K/128)*128 = r.iy*z.K ∧
    (r.iz*z.K/128)*128 = r.iz*z.K)
structure Entry (r : Row) (z : OpeningGroup) : Prop where
  hi : (r.hi:ℝ)/128 ≤ z.H
  gap : (z.G:ℝ)/z.d ≤ (r.lo:ℝ)/256 - (r.hi:ℝ)/128 + 2*((r.iy:ℝ)/128)
  lower : val z.m ≤ val r.m
  upper : val r.s ≤ val z.W
  low : 99 ≤ (r.lo:ℝ)/128
  max : (r.hi:ℝ)/128 ≤ 4600
  zmin : 9.875 ≤ (r.iz:ℝ)/128
  zmax : (r.iz:ℝ)/128 ≤ ((r.lo:ℝ)/128)/10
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
  · have ht : (1264:ℝ) ≤ r.iz := by exact_mod_cast hz
    linarith only [ht]
  · have ht : 10*(r.iz:ℝ) ≤ r.lo := by exact_mod_cast hZ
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
end
end SpectralChen.Resolvent.Finite.Central3
namespace SignedReflection.Packets.HalfLine
namespace TFinite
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
variable {N q d : ℕ} {z u Z Y : ℝ}
private lemma v2_exp_bound {x : ℝ} {a b m : ℕ}
    (hb : 0 < b) (hm : 0 < m) (ha : x = (a:ℝ)/b)
    (h : m*prec ≤ lower a b) : (m:ℝ) ≤ exp x := by
  rw [ha]
  exact (log_le_iff_le_exp (by positivity : 0 < (m:ℝ))).mp (log_bound hm hb h)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
private lemma v2_shallow (hn : 4 ≤ N) (hL : 106 ≤ log N)
    (hp : q.Prime) (hu : (q:ℝ) ≤ exp (0.19*log N)) :
    tS N z (sq q) ≤ (N:ℝ)/6*1.002 * (1/((q:ℝ)-1)-1/(q:ℝ)) := by
  rw [←Corrections.inverse_totient hp]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hv : q ∣ N
  · have hzero : tS N z (sq q) = 0 := by
      apply sum_eq_zero
      intro n h
      obtain ⟨hl,_,hc,_⟩ := mem_rows.mp h
      exact ite_eq_right (fun hd => tNoCommon hl hc hp
        ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hd) hv)
    rw [hzero]
    positivity
  have hd : 0 < q^2 := pow_pos hp.pos 2
  have : NeZero (q^2) := ⟨hd.ne'⟩
  have hdl : ((q^2:ℕ):ℝ) ≤ exp (0.38*log N) := by
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (by positivity) hu 2).trans_eq
    rw [pow_two,←exp_add]; congr 1; ring
  have hlog : 3000*log N ≤ exp (0.12*log N) := by
    have ha : (318000:ℝ) ≤ exp 12.72 := by
      have h := v2_exp_bound (x:=12.72) (a:=1272) (b:=100) (m:=318000)
        (by decide) (by decide) (by norm_num) (by decide +kernel)
      exact_mod_cast h
    have ht := mul_le_mul ha (add_one_le_exp (0.12*log N-12.72))
      (by linarith only [hL]) (exp_pos _).le
    rw [←exp_add,add_sub_cancel] at ht
    linarith only [ht,hL]
  have hfoo : ((q^2:ℕ):ℝ)*(3000*log N) ≤ √N := by
    apply (mul_le_mul hdl hlog (by linarith only [hL]) (exp_pos _).le).trans_eq
    rw [←exp_add,show 0.38*log N + 0.12*log N = log (√N) by rw [log_sqrt hN.le]; ring,
      exp_log (by positivity)]
  have hfit : ((q^2:ℕ):ℝ) ≤ √N :=
    (le_mul_of_one_le_right (by positivity) (by linarith only [hL])).trans hfoo
  have hφ : 0 < ((q^2).totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have ht : ((q^2).totient:ℝ) ≤ ((q^2:ℕ):ℝ) := Nat.cast_le.mpr (Nat.totient_le _)
  have hp' := (band_price3 hL le_rfl hfit).ap_bound
    ((hp.coprime_iff_not_dvd.mpr hv).symm.pow_right _)
  have hh : √N * (eta * (3*log N/2) + 0.601) ≤ 0.002 * ((N:ℝ)/6) / (q^2).totient := by
    have hg : eta * (3*log N/2) + 0.601 ≤ log N := by unfold eta; linarith only [hL]
    apply (mul_le_mul_of_nonneg_left hg (sqrt_nonneg (N:ℝ))).trans
    rw [le_div_iff₀ hφ]
    have hl := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right ht (by linarith only [hL] : 0 ≤ 3000*log N)).trans hfoo)
      (sqrt_nonneg (N:ℝ))
    rw [mul_self_sqrt hN.le] at hl
    linarith only [hl]
  apply (drop_sieve N (q^2) hn).trans
  rw [←div_eq_mul_one_div]
  rw [mul_div_assoc (0.002:ℝ)] at hh
  rw [show (N:ℝ)/6*1.002/(q^2).totient = (N:ℝ)/6/(q^2).totient*1.002 by ring]
  linarith only [(abs_le.mp hp').2,hh]
private lemma v2_tail (G : GRH) (hu : 9.875 ≤ u) (hv : u ≤ log N)
    (hN : 4 ≤ N) (s : Finset ℕ) (hs : s ⊆ outer N (exp u)) :
    (∑ q ∈ s, (1/((q:ℝ)-1)-1/(q:ℝ))) ≤ (1/u+0.003)*exp (-u) := by
  apply (Middle.initial_high G hu).square (by linarith only [hu]) hv
  intro q hq
  obtain ⟨hqN,hp,hl⟩ := mem_filter.mp (hs hq)
  rw [exp_log (by exact_mod_cast (show 0 < N by omega) : 0 < (N:ℝ))]
  exact ⟨hp,hl,Nat.cast_le.mpr (mem_range.mp hqN).le⟩
set_option maxHeartbeats 5000000 in
lemma square_layers_v2 (G : GRH) (geo : Corrections.Geometry N Z Y) :
    (∑ q ∈ band N (exp Z) (exp Y), tS N (exp Z) (sq q)) / 2 +
      ∑ q ∈ outer N (exp Y), tS N (exp Z) (sq q) ≤
    (N:ℝ)/6 * (0.501*(1/Z+0.003)*exp (-Z) +
      0.212*log N*exp (-(0.19*log N))) := by
  let t := 0.19*log N
  let w := fun q => tS N (exp Z) (sq q)
  have hZ : Z ≤ t := by unfold t; linarith only [geo.zmax,geo.low]
  have hY : t ≤ Y := by unfold t; linarith only [geo.ymin,geo.low]
  have ht : t ≤ log N := by unfold t; linarith only [geo.low]
  have ht' : 20 ≤ t := by unfold t; linarith only [geo.low]
  have hL : 0 < log N := by linarith only [geo.low]
  have hs : band N (exp Z) (exp t) ⊆ outer N (exp Z) := filter_subset _ _
  have h₁ : ∑ q ∈ band N (exp Z) (exp t), w q ≤
      (N:ℝ)/6*1.002*((1/Z+0.003)*exp (-Z)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (v2_tail G geo.zmin (hZ.trans ht) geo.hn _ hs) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun q h => v2_shallow geo.hn geo.low
      (mem_filter.mp (hs h)).2.1 (mem_filter.mp h).2
  have h₂ : ∑ q ∈ outer N (exp t), w q ≤
      (N:ℝ)*(2*log N/3)*(0.053*exp (-t)) := by
    have hm := v2_tail G (geo.zmin.trans hZ) ht geo.hn _ (Subset.refl _)
    have hfrac : 1/t+0.003 ≤ 0.053 := by
      linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<20) ht']
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_right hfrac (exp_pos _).le)) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun q h => tSquare_piece geo.hn (mem_filter.mp h).2.1
  have h₃ : 0 ≤ ∑ q ∈ band N (exp t) (exp Y), w q :=
    sum_nonneg fun _ _ => tS_nonneg geo.hn _
  change (∑ q ∈ band N (exp Z) (exp Y), w q) / 2 + ∑ q ∈ outer N (exp Y), w q ≤
    (N:ℝ)/6 * (0.501*(1/Z+0.003)*exp (-Z)+0.212*log N*exp (-t))
  have hzt := Corrections.split_outer N (exp_le_exp.mpr hZ) w
  have hty := Corrections.split_outer N (exp_le_exp.mpr hY) w
  have hzy := Corrections.split_outer N (exp_le_exp.mpr (hZ.trans hY)) w
  linarith only [h₁,h₂,h₃,hzt,hty,hzy]
set_option maxHeartbeats 5000000 in
private lemma v2_inner {Z₀ a : ℝ} (geo : Corrections.Geometry N Z Y) (hz : Z₀ ≤ Z)
    (hz₀ : 0 ≤ Z₀) (ha : 0 ≤ a)
    (h : 0.501*(1+0.003*Z₀) ≤ a*0.738*exp Z₀) :
    0.501*(1/Z+0.003)*exp (-Z) ≤ a*V N (exp Z) := by
  have hh := mul_le_mul h (add_one_le_exp (Z-Z₀))
    (by linarith only [hz]) (by positivity)
  rw [mul_assoc (a*0.738),←exp_add,add_sub_cancel] at hh
  have hm := mul_le_mul_of_nonneg_left geo.density (by positivity : 0 ≤ a*exp Z)
  have hZ : 0 < Z := by linarith only [geo.zmin]
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ hZ
  rw [show Z*(0.501*(1/Z+0.003))=0.501*(1+0.003*Z) by field_simp]
  linarith only [hm,hh,hz,mul_nonneg hz₀ (sub_nonneg.mpr hz)]
set_option maxHeartbeats 5000000 in
private lemma v2_outer {L b : ℝ} (geo : Corrections.Geometry N Z Y)
    (hl : L ≤ log N) (hl₀ : 11 ≤ L) (hb : 0 ≤ b)
    (h : 0.212*L^2 ≤ b*7.38*exp (0.19*L)) :
    0.212*log N*exp (-(0.19*log N)) ≤ b*V N (exp Z) := by
  have hL : 0 < L := by linarith only [hl₀]
  have hN : 0 < log N := hL.trans_le hl
  have hx : log N / L ≤ exp (0.095*(log N-L)) := by
    apply le_trans _ (add_one_le_exp _)
    rw [div_le_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_right hl₀ (sub_nonneg.mpr hl),hl]
  have hh := mul_le_mul h (pow_le_pow_left₀ (by positivity) hx 2)
    (by positivity) (by positivity)
  rw [show 0.212*L^2*(log N/L)^2 = 0.212*(log N)^2 by field_simp,
    mul_assoc (b*7.38),pow_two (exp _),←exp_add,←exp_add,
    show 0.19*L+(0.095*(log N-L)+0.095*(log N-L)) = 0.19*log N by ring] at hh
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ hN
  linarith only [hh,mul_le_mul_of_nonneg_left geo.unit
    (by positivity : 0 ≤ b*exp (0.19*log N))]
theorem v2Cost (G : GRH) (geo : Corrections.Geometry N Z Y)
    {L Z₀ a b : ℝ} (hl : L ≤ log N) (hz : Z₀ ≤ Z) (hl₀ : 11 ≤ L)
    (hz₀ : 0 ≤ Z₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0.501*(1+0.003*Z₀) ≤ a*0.738*exp Z₀)
    (hq : 0.212*L^2 ≤ b*7.38*exp (0.19*L)) :
    (∑ q ∈ band N (exp Z) (exp Y), tS N (exp Z) (sq q)) / 2 +
      ∑ q ∈ outer N (exp Y), tS N (exp Z) (sq q) ≤ (a+b)*B .first N (exp Z) := by
  apply (square_layers_v2 G geo).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (v2_inner geo hz hz₀ ha hp) (v2_outer geo hl hl₀ hb hq)) (by positivity)).trans_eq
  unfold B
  ring
end TFinite
namespace TFlex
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
open SpectralChen.Lanes
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem ordinary_book_v2_precise {L Z₀ c d : ℝ} (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : L ≤ log N) (hz : Z₀ ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H')
    (hl₀ : 11 ≤ L) (hz₀ : 0 ≤ Z₀) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0.501*(1+0.003*Z₀) ≤ c*0.738*exp Z₀)
    (hq : 0.212*L^2 ≤ d*7.38*exp (0.19*L)) :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + (c+d)) := by
  intro b
  have hh := ordinary_result hr hn he G ha hb hprice h
  have hsum := amount G hn hk hr h hh
  have h₀ : 0 ≤ b := (B_pos hn _ _).le
  have heq : (reading r z H' (r.k z)).2 ≤ val (minus r z H') := by
    rw [minus,fetch_lane,reading,view_at _ _ (show r.k z < z.n from h.fits)]
    exact min_le_right _ _
  constructor
  · apply le_trans _ hh.unmarked
    exact mul_le_mul_of_nonneg_left (by linarith only [heq]) h₀
  · rw [TFinite.tDebit,TFinite.t_active]
    unfold b
    linarith only [hsum,TFinite.v2Cost G hh.geo hl hz hl₀ hz₀ hc hd hp hq]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem ordinary_book_v2_111 (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : 111 ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H') :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + 0.0000361) := by
  rw [show (0.0000361:ℝ) = 0.00003585+0.00000025 by norm_num]
  apply ordinary_book_v2_precise (L:=111) (Z₀:=9.879) (c:=0.00003585) (d:=0.00000025) G he hn hk hr ha hb
    hl (by linarith only [hl,hz]) hprice h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h₁ := TFinite.v2_exp_bound (x:=9.879) (a:=9879) (b:=1000) (m:=19516)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₁]
  · have h₂ := TFinite.v2_exp_bound (x:=0.19*111) (a:=2109) (b:=100) (m:=1443014261)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₂]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem ordinary_book_v2_120 (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : 120 ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H') :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + 0.0000162) := by
  rw [show (0.0000162:ℝ) = 0.00001614+0.00000006 by norm_num]
  apply ordinary_book_v2_precise (L:=120) (Z₀:=10.68) (c:=0.00001614) (d:=0.00000006) G he hn hk hr ha hb
    hl (by linarith only [hl,hz]) hprice h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h₁ := TFinite.v2_exp_bound (x:=10.68) (a:=10680) (b:=1000) (m:=43477)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₁]
  · have h₂ := TFinite.v2_exp_bound (x:=0.19*120) (a:=2280) (b:=100) (m:=7978370264)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₂]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem ordinary_book_v2_135 (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : 135 ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H') :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + 0.00000427) := by
  rw [show (0.00000427:ℝ) = 0.000004266+0.000000004 by norm_num]
  apply ordinary_book_v2_precise (L:=135) (Z₀:=12.015) (c:=0.000004266) (d:=0.000000004) G he hn hk hr ha hb
    hl (by linarith only [hl,hz]) hprice h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h₁ := TFinite.v2_exp_bound (x:=12.015) (a:=12015) (b:=1000) (m:=165214)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₁]
  · have h₂ := TFinite.v2_exp_bound (x:=0.19*135) (a:=2565) (b:=100) (m:=137928324569)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₂]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem ordinary_book_v2_150 (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Entry r z) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : 150 ≤ log N) (hz : 0.089*log N ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H') :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + 0.00000113) := by
  rw [show (0.00000113:ℝ) = 0.000001129+0.000000001 by norm_num]
  apply ordinary_book_v2_precise (L:=150) (Z₀:=13.35) (c:=0.000001129) (d:=0.000000001) G he hn hk hr ha hb
    hl (by linarith only [hl,hz]) hprice h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h₁ := TFinite.v2_exp_bound (x:=13.35) (a:=13350) (b:=1000) (m:=627814)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₁]
  · have h₂ := TFinite.v2_exp_bound (x:=0.19*150) (a:=2850) (b:=100) (m:=2384474784797)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₂]
end TFlex
end SignedReflection.Packets.HalfLine
namespace ChenTent
namespace Middle
open Finset Real
variable {N : ℕ}
lemma size99 (hL : 99 ≤ Real.log N) : 10^10 ≤ N := by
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
private lemma error_at99 (hx : 0 < X) (hd : 0 < d) (hdx : d ≤ X)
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
theorem clean_cost99 (hL : 99 ≤ Real.log N) (hn : 0 < N) (hx : 0 < X) (hd : 0 < d) (hdx : d ≤ X)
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
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ => error_at99 hx hd hdx χ N t heq)).trans ?_)
  rw [sum_add_distrib,← sum_filter,← sum_filter,← mul_sum,← mul_sum]
  linarith only [hpow,hdiv]
end
section
namespace Clock
open Real SignedReflection.Targets SpectralChen.Intervals.Rows.Quadratic
variable {N X n d f : ℕ}
set_option maxHeartbeats 5000000 in
lemma clean_bound99 [NeZero d] (hL : 99 ≤ Real.log N) (hdx : d ≤ N/4) {l : ℝ} (hl : 10 ≤ l) (hd : log d ≤ l)
    (χ : DirichletCharacter ℂ d) :
    ‖transform N (clean N (N/4)) χ - center (N/4) χ.conductor‖ ≤
      2.69 * √N + 1.875 * √N * l := by
  have hn := Middle.size99 hL
  have hx : 10^8 ≤ N/4 := by omega
  have hf : log (χ.conductor:ℝ) ≤ l :=
    (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero χ.conductor_ne_zero))
      (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos _) χ.conductor_dvd_level))).trans hd
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h1 := clean_cost99 (N:=N) (X:=N/4) hL (by omega) (by omega) (NeZero.pos _) hdx χ rfl
  have h2 := raw_bound hx (by omega : 4*(N/4) ≤ N) hl hf χ.primitiveCharacter_isPrimitive
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (transform N (raw (N/4)) χ.primitiveCharacter) _).trans
  have hs := ChenLoghat.Correction.large_root (by linarith only [hL] : 21 ≤ Real.log N)
  linarith only [h1,h2,hs.1,hs.2]
end Clock
end
end TAux
end ChenTent
namespace SignedReflection.Packets.HalfLine
namespace TFlex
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
section
lemma support_quarter99 [NeZero d] (hL : 99 ≤ log N) (hdx : d ≤ N/4) :
    Support N d (TFinite.weight N) := by
  have hn := ChenTent.Middle.size99 hL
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
lemma band_price99 [NeZero d] (hL : 99 ≤ log N) (hdx : d ≤ N/4)
    (hl : 10 ≤ l) (hd : log d ≤ l) :
    Band N d (TFinite.weight N) ((N:ℝ)/6) (√N * (0.625*l + 0.90)) := by
  have hn := ChenTent.Middle.size99 hL
  intro χ
  have hχ := ChenTent.TAux.Clock.clean_bound99 hL hdx hl hd χ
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
theorem inlet99 (hL : 99 ≤ log N) (hl : 10 ≤ l) (hd : log d ≤ l) (hne : 0 < d)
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
  have hsup := support_quarter99 hL hc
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
      apply (band_price99 hL (h₁.trans hc) h₂ h₃).widen
      exact le_of_eq (by ring)
    apply (Band.ladder hnt hi' hb (show 0 ≤ √N*0.625 by positivity) hlocal hs).widen
    unfold baseFee slope
    exact le_of_eq (by ring)
set_option maxHeartbeats 5000000 in
theorem mix99 (hL : 99 ≤ log N) (hl : 10 ≤ l) (hd : log d ≤ l) (hne : 0 < d)
    (hnd : (J ++ I).Nodup) (hp : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (hc : (J ++ I).prod*d ≤ N/4) (hN : N.Coprime d)
    (hs : (J.map g).sum ≤ 1) (k : ℕ) :
    |ap N d (W N (masked N I (TFinite.weight N)) k J []) -
      prob N I * ((N:ℝ)/6) * main k J / d.totient| ≤ v I * √N * fees l I J k := by
  have h := inlet99 hL hl hd hne hnd hp hc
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
lemma focal99 {C : ℝ} (hJc : prob N J ≤ C * v J) (hL : 99 ≤ log N) (hl : 10 ≤ l) (hd : log d ≤ l) (hne : 0 < d)
    (hnd : (J ++ I).Nodup) (hp : ∀ p ∈ J ++ I, p.Prime ∧ 3 ≤ p ∧ p.Coprime d)
    (hc : (J ++ I).prod*d ≤ N/4) (hN : N.Coprime d)
    (hs : (J.map g).sum ≤ 1) (hr : parity rev j) :
    sg rev * (ap N d (masked N (J ++ I) (TFinite.weight N)) -
      prob N (J ++ I) * ((N:ℝ)/6) / d.totient) ≤
      prob N (J ++ I) * ((N:ℝ)/6) / d.totient * bias rev j J +
      C * (v I * √N * fees l I J j) := by
  have hn := ChenTent.Middle.size99 hL
  have hJ : ∀ p ∈ J, 3 ≤ p := fun p ht => (hp p (List.mem_append_left _ ht)).2.1
  have hI : ∀ p ∈ I, 3 ≤ p := fun p ht => (hp p (List.mem_append_right _ ht)).2.1
  obtain ⟨hJd,hId,_⟩ := List.nodup_append.mp hnd
  obtain ⟨a,_,c⟩ := prob_range (N:=N) hJd hJ
  have hpj := c.le.trans a
  have hvi := (prob_range (N:=N) hId hI).2.2
  have ht := clip (d:=d) (I:=I) (by omega : 4 ≤ N) hJ hJd hr
  have hm := mix99 hL hl hd hne hnd hp hc hN hs j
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
lemma quarter99 (hn : 0 < N) (hL : 99 ≤ log N) (hd : 0 < d)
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
theorem slice99 (B : Base N q b z P) (hL : 99 ≤ log N)
    (hR : P ++ seven = K ++ L) (hA : A.Nodup) (hs : A ⊆ K) (ha : ∀ p ∈ A, ¬p ∣ N)
    (hf : log ↑(q*A.prod:ℕ) ≤ log N / 2) (hl : log ↑(q*A.prod:ℕ) ≤ l)
    (hsize : log L.prod ≤ 40) : Slice N q P K L A l := by
  have hk : A ⊆ P ++ seven := by rw [hR]; exact List.Subset.trans hs (List.subset_append_left _ _)
  have hi : L ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
  obtain ⟨hj,hqj,_⟩ := B.arith hk
  obtain ⟨hip,_,_⟩ := B.arith hi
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
  refine ⟨hne,hl,hR,hid,hh,quarter99 B.hn hL hne hf (list_primes_pos hip) hsize,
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
open SignedReflection.Packets.FinitePrime (Base)
open SignedReflection.Reciprocal.S09 (Row ordinaryReading)
open SignedReflection.Reciprocal.Clock (P P_seven_nodup)
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q k : ℕ} {P : List ℕ} {z t w : ℝ} {U : Bounds}
set_option maxHeartbeats 5000000 in
theorem tPrime_root99 (hL : 99 ≤ log N)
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
theorem prime_identity99 (hn : 4 ≤ N) (hL : 99 ≤ log N) (he : Even N) (hq : 0 < q)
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
  rw [tPrime_root99 hL hcover he,reference_value hP hcover]
  field_simp
  ring
set_option maxHeartbeats 5000000 in
theorem prime_reading99 (hn : 4 ≤ N) (hL : 99 ≤ log N) (he : Even N) (hq : 0 < q)
    (hP : (P++seven).Nodup)
    (hcover : ∀ p, p ∈ P ++ seven ↔ p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z)
    (hc : Covers (data N q z P) 1 t w [] (P++seven) U)
    (hk : k*w ≤ t - log q) :
    B .first N z * (1 - (U k).2) / q.totient ≤ tS N z q ∧
    tS N z q ≤ B .first N z * (1 + (U k).1) / q.totient := by
  have hφ : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [div_le_iff₀ hφ,le_div_iff₀ hφ,prime_identity99 hn hL he hq hP hcover]
  obtain ⟨hu,hd⟩ := hc [] (by simp) (by simp) k (by
    simpa [Fits,Sample.logProduct,data] using hk)
  have h := (B_pos hn .first z).le
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hd]) h,
    mul_le_mul_of_nonneg_left (by linarith only [hu]) h⟩
end TFinite
end SignedReflection.Packets.HalfLine
namespace SpectralChen.Resolvent.Finite
open SignedStep
set_option maxHeartbeats 5000000 in
private theorem error_advance99 {g l a b a₀ b₀ C : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 1/2) (hl : 0 ≤ l) (hl' : l ≤ 1/100)
    (hc : 0 ≤ C)
    (ha : |a-a₀| ≤ 2*l*(g*C)) (hb : |b-b₀| ≤ 2*l*C)
    (ha₀ : |a₀| ≤ g*C) (hb₀ : |b₀| ≤ C) :
    |(1+g*l)*a - g*l*b - a₀| ≤ 3.6*l*(g*C) := by
  have he : (1+g*l)*a - g*l*b - a₀ =
      (a-a₀) + (g*l*a - g*l*b) := by ring
  have ha' : |a| ≤ 2*l*(g*C)+g*C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp ha,abs_le.mp ha₀]
  have hb' : |b| ≤ 2*l*C+C := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hb,abs_le.mp hb₀]
  have hsmall : 2*l*g + g + 2*l + 1 ≤ 1.6 := by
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
theorem all_error99 (h : HitsBound N F A C) (hc : 0 ≤ C)
    (hA : ∀ p ∈ A, 3 ≤ p) {l : ℕ → ℝ}
    (hl : ∀ i, 0 ≤ l i ∧ l i ≤ 1/100 ∧ l (i+1) = l i / 2) (i : ℕ) :
    |F (packet (hit N) g l i A) - F (bits N A)| ≤
      3.6*l i*(C*(A.map g).prod) := by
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
    have hp₀ := all_error h₀ hc ha hl (i+1)
    have hp₁ := all_error h₁ (mul_nonneg hg hc) ha hl (i+1)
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
    apply error_advance99 hg hg' (hl i).1 (hl i).2.1 (mul_nonneg hc hprod)
      (b₀ := F (bits N A)) (a := G (packet (hit N) g l (i+1) A))
    · rw [(hl i).2.2,mul_assoc (g p)] at hp₁
      linarith only [hp₁]
    · rw [(hl i).2.2] at hp₀
      linarith only [hp₀]
    · rw [←mul_assoc]
      exact h₁ A (List.Sublist.refl A)
    · exact h₀ A (List.Sublist.refl A)
end SpectralChen.Resolvent.Finite
namespace SignedReflection
namespace Packets.HalfLine
namespace TFlex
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
section
variable {t : ℝ} {J I A : List ℕ}
open ChenLoghat.Wide
open ChenLoghat.Wide.Mixed (trim poly W Source pass main alpha beta)
variable {rev : Bool}
namespace Perturbation
variable {D : Sample} {s cap k : ℝ} {R J I : List ℕ} (h : Lattice D s cap k R)
include h
set_option maxHeartbeats 5000000 in
theorem project99 (he : R = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ D.N) :
    |E D I A - D.factor A * (D.μ (joint D.N I A) - D.μ₀ (joint D.N I A))| ≤
      3.6*D.lam 1*k*s ∧ D.factor A * D.μ₀ (joint D.N I A) ≤ v I * s := by
  have hc : 0 < D.C := lt_of_lt_of_le zero_lt_one h.scale
  have hs := h.coeff
  have hq := Nat.totient_pos.mpr h.conductor
  have hm : 0 < D.M := by unfold Sample.M; split <;> norm_num
  have hu : 0 < unitPrice D s := by unfold unitPrice; positivity
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one h.budget
  have ho : ∀ p ∈ A, 3 ≤ p := fun p hp => h.odd p (by simp [he,ha.subset hp])
  have hG := g_product_pos ho
  have hcancel : D.factor A * (unitPrice D s * (A.map g).prod) = s / D.C := by
    unfold Sample.factor unitPrice
    rw [mul_mul_mul_comm,factor_cancel ho]
    field_simp
  have hf : 0 ≤ D.factor A :=
    nonneg_of_mul_nonneg_left (le_trans (by positivity) hcancel.ge) (mul_pos hu hG)
  have hbound : HitsBound D.N (restrictBy (D.μ - D.μ₀) (prefixMask D.N I)) A
      (k * unitPrice D s) := by
    intro K hj
    have hJ := g_product_pos (A:=K) fun p hp => ho p (hj.subset hp)
    have hact' := fun p hp => hact p (hj.subset hp)
    obtain ⟨a,b⟩ := h.actual J I K he (hj.trans ha) hact'
    obtain ⟨c,d,_⟩ := h.reference J I K he (hj.trans ha) hact'
    have hd := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hu.le h.budget) hJ.le
    change |D.μ (joint D.N I K) - D.μ₀ (joint D.N I K)| ≤ _
    exact abs_le.mpr ⟨by linarith only [a,d,hd],by linarith only [b,c]⟩
  obtain ⟨_,_,d⟩ := h.reference J I A he ha hact
  have hE := all_error99 hbound (mul_pos hk hu).le ho (lam_small h.large) 1
  let W := D.μ (joint D.N I A) - D.μ₀ (joint D.N I A)
  have hF : |E D I A - D.factor A * W| ≤ 3.6*D.lam 1*k*s := by
    unfold E SpectralChen.SignedStep.measure
    rw [←mul_sub,abs_mul,abs_of_nonneg hf]
    apply (mul_le_mul_of_nonneg_left hE hf).trans
    have hl := (lam_small h.large 1).1
    calc
      _ = (3.6*D.lam 1*k) * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
      _ ≤ _ := by
        rw [hcancel]
        exact mul_le_mul_of_nonneg_left (div_le_self hs.le h.scale) (by positivity)
  refine ⟨hF,?_⟩
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left d hf
    _ = (D.C * v I) * (D.factor A * (unitPrice D s * (A.map g).prod)) := by ring
    _ = _ := by rw [hcancel]; field_simp
end Perturbation
set_option maxHeartbeats 5000000 in
theorem transfer_packet99 {D : Sample} {x fee cap κ : ℝ} {R : List ℕ}
    (h : Lattice D 1 cap κ R) (hs : 3.6*D.lam 1*κ ≤ 0.0003*v I)
    (hC : 1 ≤ D.C * D.M)
    (he : R = J ++ I) (ha : A.Sublist J) (hact : ∀ p ∈ A, ¬p ∣ D.N)
    (hp : ∀ p ∈ A, Nat.Prime p) (hv : 0 < v I) (hx : 0 ≤ x) (hf : 0 ≤ fee)
    (ht : ((D.Q*A.prod:ℕ):ℝ) / √D.N ≤ exp (-t))
    (hh : sg rev * ((D.μ - D.μ₀) (joint D.N I A)) ≤
      D.μ₀ (joint D.N I A) * x + D.C * D.M * v I * (6 / √D.N) * fee) :
    sg rev * value D 1 I A ≤ 0.0003 + x + 6 * fee * exp (-t) := by
  obtain ⟨h₁,h₂⟩ := Perturbation.project99 h he ha hact
  rw [mul_one] at h₁ h₂
  obtain ⟨hfn,hfc⟩ := factor_le D (by linarith only [hC]) hp
  have hu : D.factor A * (D.C * D.M) ≤ ((D.Q*A.prod:ℕ):ℝ) :=
    (le_div_iff₀ (by linarith only [hC])).mp hfc
  have hpkt : sg rev * (E D I A - D.factor A * (D.μ (joint D.N I A) - D.μ₀ (joint D.N I A))) ≤
      0.0003 * v I := by
    apply le_trans _ (h₁.trans hs)
    cases rev
    · simp only [sg,Bool.false_eq_true,ite_false,one_mul]; exact le_abs_self _
    · simp only [sg,ite_true,neg_one_mul]; exact neg_le_abs _
  have hz := ((div_le_div_of_nonneg_right hu (sqrt_nonneg (D.N:ℝ))).trans ht)
  have hf' := mul_le_mul_of_nonneg_left hz (show 0 ≤ 6 * v I * fee by positivity)
  have hx' := mul_le_mul_of_nonneg_right h₂ hx
  rw [LinearMap.sub_apply] at hh
  have h₃ := mul_le_mul_of_nonneg_left hh hfn
  rw [value,mul_one,←mul_div_assoc,div_le_iff₀ hv]
  simp only [div_eq_mul_inv] at hf' h₃
  linarith only [hpkt,hf',hx',h₃]
end
section
variable {N d q b k : ℕ} {H R z t h l r w : ℝ} {P J I K A : List ℕ} {U : Bounds}
open ChenLoghat.Wide
open ChenLoghat.Wide.Mixed (trim poly W Source pass main alpha beta)
section
variable {j : ℕ} {rev : Bool}
set_option maxHeartbeats 5000000 in
theorem direct_joint99 (B : Base N q b z P) (hL : 99 ≤ log N)
    (hl : 10 ≤ l) (S : Slice N q P K I A l) :
    |(average N q - primeReference P q) (joint N I A)| ≤
      2^I.length * v I * (6/√N * baseFee l I) := by
  have hd : ([] ++ I).Nodup := S.nodup
  have hw := mix99 hL hl S.modBound S.live hd S.good S.limit S.cop (by simp) 0
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  rw [LinearMap.sub_apply,S.obs,S.mean,←sub_div,abs_div,abs_of_pos (by positivity : 0 < (N:ℝ)/6)]
  have he : W N (masked N I (TFinite.weight N)) 0 [] [] = masked N I (TFinite.weight N) := by
    funext n
    simp [W,Mixed.smooth]
  rw [he] at hw
  simp only [Mixed.main,Mixed.poly_zero,mul_one,fees,Mixed.alpha,Mixed.beta,
    Mixed.disc_zero,mul_zero,add_zero,one_mul] at hw
  apply (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ (N:ℝ)/6)).trans
  apply le_of_eq
  have hsqrt : 0 < √N := by positivity
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring
set_option maxHeartbeats 5000000 in
theorem mixed_joint99 (B : Base N q b z P) (hL : 99 ≤ log N)
    (hl : 10 ≤ l) (S : Slice N q P K (J ++ I) A l)
    (hs : (J.map g).sum ≤ 1) (hr : parity rev j) :
    sg rev * ((average N q - primeReference P q) (joint N (J ++ I) A)) ≤
      primeReference P q (joint N (J ++ I) A) * bias rev j J +
      (data N q z P).C * (data N q z P).M * v (J ++ I) * (6/√N) * (fees l I J j / v J) := by
  have hm := focal99 (subdensity B S.mask) hL hl S.modBound S.live
    S.nodup S.good S.limit S.cop hs hr
  have hv := (prob_range (N:=N) (List.nodup_append.mp S.nodup).1
      (fun p h => (S.good p (List.mem_append_left _ h)).2.1)).2.2
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr B.hn
  have hsqrt : 0 < √N := by positivity
  have hd : (data N q z P).M = 1 := rfl
  rw [LinearMap.sub_apply,S.obs,S.mean,←sub_div,←mul_div_assoc,hd,mul_one,Mixed.v_mul]
  apply (div_le_div_of_nonneg_right hm (by positivity : 0 ≤ (N:ℝ)/6)).trans
  rw [add_div, mul_div_right_comm]
  apply add_le_add le_rfl
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring
set_option maxHeartbeats 5000000 in
theorem direct99 (B : Base N q b z P) (hL : 99 ≤ log N)
    (hR : P ++ seven = K ++ I) (ha : A.Sublist K)
    (ht : t ≤ log N / 2) (hx : 0 ≤ k*h) (hf : Fits (data N q z P) t h A k)
    (hl : 10 ≤ l) (hl' : t-k*h ≤ l) (hsize : log I.prod ≤ 40) :
    |value (data N q z P) 1 I A| ≤
      6 * 1.00001 * 2^I.length * baseFee l I * exp (-(k*h)) := by
  let D := data N q z P
  have hsub : A ⊆ P ++ seven := by
    rw [hR]; exact List.Subset.trans ha.subset (List.subset_append_left _ _)
  have hsi : I ⊆ P ++ seven := by rw [hR]; exact List.subset_append_right _ _
  have hpa := (B.arith hsub).1
  have hamp := list_primes_pos hpa
  have hm := Nat.mul_pos B.positive hamp
  have hd := B.nodup
  rw [hR] at hd
  have hv := (prob_range (N:=N) (List.nodup_append.mp hd).2.1
    (fun p h' => ((B.cover p).mp (hsi h')).2.1)).2.2
  have hfi : (k:ℝ)*h ≤ t - log ((q*A.prod:ℕ):ℝ) := by
    change k*h ≤ t - D.logProduct A at hf
    rw [logProduct_eq D B.positive hpa] at hf
    exact hf
  have hfe : log ((q*A.prod:ℕ):ℝ) ≤ t-k*h := by linarith only [hfi]
  have hshift := shift_scale B.hn hm ht hfi
  have hb : 0 ≤ baseFee l I := by unfold baseFee; linarith only [hl,log_natCast_nonneg I.prod]
  have hdens : 1 ≤ D.C * D.M := B.density (key:=0)
  apply lift_price (D:=D) B.hn hdens hpa hv hshift hb
  have had := (List.nodup_append.mp hd).1.sublist ha
  have hL' : 42 ≤ D.L := B.low
  apply packet_price hL' had (fun p h' => ((B.cover p).mp (hsub h')).2.1) _ (by positivity)
  intro J hJ hs hact
  have hjs : J ⊆ K := List.Subset.trans hs ha.subset
  have hjp := (B.arith (List.Subset.trans hs hsub)).1
  have hj := Nat.mul_pos B.positive (list_primes_pos hjp)
  obtain ⟨L,hperm,hsub'⟩ := List.subperm_iff.mp (List.subperm_of_subset hJ hs)
  have hdv : J.prod ∣ A.prod := by rw [← hperm.prod_eq]; exact hsub'.prod_dvd_prod
  have hmn := Nat.mul_le_mul_left q (Nat.le_of_dvd hamp hdv)
  have hlog := log_le_log (Nat.cast_pos.mpr hj : (0:ℝ) < ↑(q*J.prod)) (Nat.cast_le.mpr hmn)
  have hcap : log ((q*J.prod:ℕ):ℝ) ≤ log N/2 := by linarith only [hlog,hfe,ht,hx]
  exact direct_joint99 B hL hl (slice99 B hL hR hJ hjs hact hcap (hlog.trans (hfe.trans hl')) hsize)
set_option maxHeartbeats 5000000 in
theorem optional99 (B : Base N q b z P) (hL : 99 ≤ log N)
    (hc : Lattice (data N q z P) 1 1.002 (3*log N) (P ++ seven))
    (hR : P ++ seven = K ++ (J ++ I)) (ha : A.Sublist K) (hact : ∀ p ∈ A, ¬p ∣ N)
    (ht : t ≤ log N / 2) (hx : 0 ≤ k*h) (hf : Fits (data N q z P) t h A k)
    (hl : 10 ≤ l) (hl' : t-k*h ≤ l) (hsize : log (J ++ I).prod ≤ 40)
    (hv : 0.19 ≤ v (J ++ I)) (hs : (J.map g).sum ≤ 1) (hr : parity rev j) :
    sg rev * value (data N q z P) 1 (J ++ I) A ≤
      0.0003 + bias rev j J + 6 * (fees l I J j / v J) * exp (-(k*h)) := by
  let D := data N q z P
  have hsub : A ⊆ P ++ seven := by
    rw [hR]; exact List.Subset.trans ha.subset (List.subset_append_left _ _)
  have hpa := (B.arith hsub).1
  have hm := Nat.mul_pos B.positive (list_primes_pos hpa)
  have hd := B.nodup
  rw [hR] at hd
  have hfi : (k:ℝ)*h ≤ t - log ((q*A.prod:ℕ):ℝ) := by
    change k*h ≤ t - D.logProduct A at hf
    rw [logProduct_eq D B.positive hpa] at hf
    exact hf
  have hfe : log ((q*A.prod:ℕ):ℝ) ≤ t-k*h := by linarith only [hfi]
  have hshift := shift_scale B.hn hm ht hfi
  have hcap : log ((q*A.prod:ℕ):ℝ) ≤ log N/2 := by linarith only [hfe,ht,hx]
  have hA := (List.nodup_append.mp hd).1.sublist ha
  have Hs := slice99 B hL hR hA ha.subset hact hcap (hfe.trans hl') hsize
  have ho : ∀ p ∈ J, 3 ≤ p := fun p h => (Hs.good p (List.mem_append_left _ h)).2.1
  have hvj := (prob_range (N:=N) (List.nodup_append.mp Hs.nodup).1 ho).2.2
  have hpkt : 3.6*D.lam 1*(3*log N) ≤ 0.0003*v (J ++ I) := by
    change 3.6*(1/(2^1*1000*(log N)^2))*(3*log N) ≤ _
    have hp : 0 < log N := by linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left hv (by norm_num))
    field_simp
    linarith only [hL]
  exact transfer_packet99 hc hpkt (B.density (key:=0)) hR ha hact hpa
    (by linarith only [hv]) (bias_pos hr ho hvj) (div_nonneg (fees_pos ho hl I j) hvj.le)
    hshift (mixed_joint99 B hL hl Hs hs hr)
end
section
namespace Tile
set_option maxHeartbeats 5000000 in
theorem apply_price99 {m : Tile} {L : List ℕ} (hm : Verified L m)
    (B : Base N q b z P) (hL : 99 ≤ log N) (hH : log N ≤ H) (hH' : 106 ≤ H)
    (hc : Lattice (data N q z P) 1 1.002 (3*log N) (P ++ seven))
    (hR : P ++ seven = K ++ L) (ha : A.Sublist K) (hact : ∀ p ∈ A, ¬p ∣ N)
    (ht : t ≤ log N / 2) (hx : 0 ≤ k*h) (hf : Fits (data N q z P) t h A k)
    (hg : m.start ≤ k*h) :
    m.Enforces (value (data N q z P) 1 L A) (m.fee H * exp (-(k*h)) + m.adj) := by
  obtain ⟨hgate,hsize,hit⟩ := hm
  have ht₀ : m.start ≤ 32 := by
    unfold start
    have hh : (m.gate:ℝ) ≤ 8192 := by exact_mod_cast hgate
    linarith only [hh]
  have hl : 10 ≤ H/2 - m.start := by linarith only [ht₀,hL,hH]
  have hl' : t-k*h ≤ H/2 - m.start := by linarith only [ht,hH,hg]
  rcases hit with ⟨_,hi⟩ | ⟨J,I,rev,j,rfl,hw,hr,hv,hs,hb,hi⟩
  · have h₁ := direct99 B hL hR ha ht hx hf hl hl' hsize
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (hi H hH') (exp_pos _).le)
    have h₃ := h₂.trans (le_add_of_nonneg_right (show 0 ≤ m.adj by unfold adj; positivity))
    exact ⟨fun _ => (le_abs_self _).trans h₃,fun _ => (neg_le_abs _).trans h₃⟩
  · have h₁ := optional99 B hL hc hR ha hact ht hx hf hl hl' hsize hv hs hr
    have h₂ := h₁.trans (add_le_add hb (mul_le_mul_of_nonneg_right (hi H hH') (exp_pos _).le))
    rw [add_comm m.adj] at h₂
    cases rev <;> simp [sg] at h₂ hw <;> simp [Enforces,hw,h₂]
end Tile
end
section
open SpectralChen.Lanes
section
variable {cfg : OpeningGroup} {X : Pair} {H' : ℕ} {Z : ℝ}
structure Ready99 (cfg : OpeningGroup) (N q : ℕ) (z t : ℝ) (P : List ℕ) : Prop where
  low : 99 ≤ log N
  group : 106 ≤ (cfg.H:ℝ)
  high : log N ≤ cfg.H
  half : t ≤ log N/2
  lattice : Lattice (data N q z P) 1 1.002 (3*log N) (P ++ seven)
  cap : Cap (data N q z P) 1 1.0005 (P ++ seven)
  prices : Tables cfg.K cfg.n (fast cfg.K cfg.n) (slow cfg.K cfg.n)
  fit : ∀ k : ℕ, k*(1/(cfg.K:ℝ)) ≤ cfg.H/2 → k < cfg.n
lemma Ready99.endtime (h : Ready99 cfg N q z t P) : t ≤ (cfg.H:ℝ)/2 :=
  h.half.trans (by linarith only [h.high])
set_option maxHeartbeats 5000000 in
theorem apply_tiles99 (B : Base N q b z P) (ready : Ready99 cfg N q z t P)
    (hR : P ++ seven = K ++ I) {M : List Tile}
    (hv : ∀ m ∈ M, Tile.Verified I m)
    (hm : M.all (fun m => m.applies cfg) = true) (hx : X.wide cfg.n)
    (hc : Covers (data N q z P) 1 t (1/cfg.K) K I (view cfg.n 1.0005 X)) :
    Covers (data N q z P) 1 t (1/cfg.K) K I (view cfg.n 1.0005 (spend cfg M X)) := by
  induction M generalizing X with
  | nil => exact hc
  | cons m M ih =>
    rw [List.all_cons,Bool.and_eq_true] at hm
    apply ih (fun x h => hv _ (List.mem_cons_of_mem _ h)) hm.2 (m.wide hx)
    intro A ha hact k hf
    have hk : k*(1/(cfg.K:ℝ)) ≤ (cfg.H:ℝ)/2 := by
      have hn : 0 ≤ (data N q z P).logProduct A := by
        unfold Sample.logProduct
        apply add_nonneg (log_natCast_nonneg _)
        clear * - A
        induction A with
        | nil => simp
        | cons p A ih => simpa using add_nonneg (log_natCast_nonneg p) ih
      exact hf.trans ((sub_le_self _ hn).trans ready.endtime)
    have hi := ready.fit k hk
    apply Tile.enclose hx hi (hc A ha hact k hf)
    intro hg
    have hᵥ := Tile.apply_price99 (hv _ List.mem_cons_self) B ready.low ready.high ready.group ready.lattice
      hR ha hact ready.half (by positivity) hf (Tile.gate_le ready.prices.pos hg)
    exact hᵥ.mono (Tile.prices ready.prices ready.group hm.1 hi)
set_option maxHeartbeats 5000000 in
theorem execute99 (B : Base N q b z P) (ready : Ready99 cfg N q z t P)
    (hb : (zP cfg H').seed false < lim)
    (h₀ : Covers (data N q z P) 1 t (1/cfg.K) (P ++ seven) []
      (fun _ => (2*(H':ℝ),1.0005)))
    (hR : P ++ seven = K ++ I) (hs : I <:+ opening) (hr : (replay cfg H' I).2 = true) :
    Covers (data N q z P) 1 t (1/cfg.K) K I (view cfg.n 1.0005 (replay cfg H' I).1) := by
  have hlim : OpeningGroup.capInt false < lim := by decide
  have hcap := OpeningGroup.cap_le false
  induction I generalizing K with
  | nil =>
    have hx : (SpectralChen.Lanes.start cfg.n (OpeningGroup.capInt false)
      ((zP cfg H').seed false)).bounded cfg.n := ⟨fits_fill _ hb,fits_fill _ hlim⟩
    have hseed : 2*(H':ℝ) ≤ val ((zP cfg H').seed false) := by
      rw [OpeningGroup.seed_val]
      simp [zP]
    apply apply_tiles99 B ready hR (menu_valid [] hs) hr hx.wide
    rw [List.append_nil] at hR
    subst K
    exact h₀.guards ready.endtime (guards_start hlim hb hcap hseed ready.fit)
  | cons p I ih =>
    have hprev : P ++ seven = (K ++ [p]) ++ I := by simp [hR]
    have hleft : I <:+ opening := by
      obtain ⟨J,hj⟩ := hs
      exact ⟨J ++ [p],by simpa using hj⟩
    simp only [replay,Bool.and_eq_true] at hr
    have hx := Pair.check_spec hr.1.1.2
    have hrp := cfg.rate_ok hr.1.2
    obtain ⟨ha,hj⟩ := hrp.bounds ready.prices.pos
    apply apply_tiles99 B ready hR (menu_valid (p::I) hs) hr.2
      (step_wide hx hx.wide hlim hrp.upper (cfg.shift p))
    have hval := view_valid cfg.n (by norm_num : (0:ℝ) ≤ 1.0005) (replay cfg H' I).1
    have hstep := (ih hprev hleft hr.1.1.1).advance ready.lattice.coeff hR
      ready.lattice.odd ready.cap hval hj
    exact (hstep.mono (mass_mono hval ha)).guards ready.endtime
      (view_step hx hlim hrp.upper hcap ready.fit _)
end
section
variable {cfg : OpeningGroup} {H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem head99 (B : Base N q b z P) (hL : 99 ≤ log N) (hgrp : 106 ≤ (cfg.H:ℝ)) (hn : 4 ≤ N)
    (ht : t ≤ log N / 2) (hr : log N ≤ cfg.H) (hr' : 2.4125*(cfg.H:ℝ)+2.3 ≤ H')
    (he : P ++ seven = J ++ opening) (hmin : 7 ≤ log N * v (P ++ seven))
    (hh : Header cfg H') :
    Covers (data N q z P) 1 t (1/cfg.K) J opening (view cfg.n 1.0005 (initial cfg H')) ∧
      Cap (data N q z P) 1 1.0005 (P ++ seven) := by
  have hcap := lattice hn B.positive (by linarith only [B.low])
    B.nodup B.cover B.clear hmin
  have hc : Cap (data N q z P) 1 1.0005 (P ++ seven) := by
    apply TFinite.tight hcap (by linarith only [hL])
    simp only [Sample.lam,Sample.L,data]
    have h : 0 < log N := by linarith
    field_simp
    linarith only [hmin]
  obtain ⟨hbound,hvalid,htb,hv⟩ := hh
  have hT := tables_spec htb
  have hsmall : (zP cfg H').seed false < lim := by
    have h := (cfg.valid_spec hvalid).2.2.2.2.2.1
    change 13*cfg.H*SpectralChen.Lanes.S < lim at h
    change 2*H'*SpectralChen.Lanes.S < lim
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h
  have hready : Ready99 cfg N q z t P :=
    ⟨hL,hgrp,hr,ht,hcap,hc,hT,cfg.covers_range hvalid hT⟩
  have h₀ : Covers (data N q z P) 1 t (1/cfg.K) (P ++ seven) []
      (fun _ => (2*(H':ℝ),1.0005)) := by
    apply TFinite.initial hcap hc
    have hu := (lam_small hcap.large 1).2.1
    linarith only [hr,hr',hL,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)]
  exact ⟨execute99 B hready hsmall h₀ he (by simp)
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hv).1).1,hc⟩
end
end
end
section
open SpectralChen.Lanes
open SignedReflection.Reciprocal.S09 (depth)
structure Geometry99 (N : ℕ) (Z Y : ℝ) : Prop where
  hn : 4 ≤ N
  low : 99 ≤ log N
  zmin : 9.875 ≤ Z
  zmax : Z ≤ log N/10
  ymin : 0.32 * log N ≤ Y
  sum : Y+Z ≤ log N/2
  density : 0.738 ≤ Z*V N (exp Z)
namespace Geometry99
variable {N : ℕ} {Z Y : ℝ} (h : Geometry99 N Z Y)
include h
theorem unit : 7.38 ≤ log N * V N (exp Z) := by
  have hh := mul_le_mul_of_nonneg_right h.zmax (V_pos N (exp Z)).le
  linarith only [h.density,hh]
end Geometry99
structure Ordinary99 (N : ℕ) (Z Y t : ℝ) (i j : ℕ) (z : OpeningGroup) (H' : ℕ) (W : Bounds) : Prop where
  geo : Geometry99 N Z Y
  group : 106 ≤ (z.H:ℝ)
  price : 2.4125*(z.H:ℝ)+2.3 ≤ H'
  even : Even N
  grh : GRH
  positive : 0 < z.K
  head : Header z H'
  upper : log N ≤ z.H
  half : t ≤ log N / 2
  width : Y ≤ t
  budget : i/(z.K:ℝ) = t
  cutoff : j/(z.K:ℝ) = Y
  transfer : Transfer N Z t z H' W
open SpectralChen.Lanes
open SpectralChen.Intervals.Rows.Ordered.Grid (extra)
open SignedReflection.Reciprocal.S09 (depth)
variable {z : OpeningGroup} {r : Row} {R N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem verified_transfer99 (G : GRH) (hv : verified z H' = true)
    (ha : accept z H' (depth z) R = true)
    (hl : r.lower z ≤ R) (hp : pays (extra z.K (r.lower z)) = true)
    (hk : z.K ∣ 32) (hr : Central3.Entry r z) (hf : r.k z < z.n) :
    Transfer N (r.iz/128) (r.lo/256) z H' (reading r z H') := by
  intro q b _ h₀ hc
  have hK := hr.hk
  have he : (r.iz:ℝ)/128 = (r.lower z:ℝ)/z.K := hr.z_eq.symm
  have hZ := hr.zmin
  have hR : firstBin z.K ≤ r.lower z := by
    have hz : (153:ℝ)/32 ≤ (r.lower z:ℝ)/z.K := by linarith only [he,hZ]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at hz
    have hh : z.K*153 ≤ r.lower z*32 := by rw [Nat.mul_comm z.K]; exact_mod_cast hz
    unfold firstBin
    exact (Nat.div_le_div_right (c:=32) hh).trans (by rw [Nat.mul_div_cancel _ (by decide : 0<32)])
  have hmax : ∀ k : ℕ, k*(1/(z.K:ℝ)) ≤ (r.lo:ℝ)/128/2 → k < z.n := by
    intro k h
    have hk' : (k:ℝ)/z.K ≤ (r.k z:ℝ)/z.K := by
      change (k:ℝ)/z.K ≤ (↑(r.lo*z.K/256:ℕ):ℝ)/z.K
      rw [hr.i_eq]
      rw [←div_eq_mul_one_div] at h
      linarith only [h]
    have hle : k ≤ r.k z := by
      exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp hk'
    exact hle.trans_lt hf
  have hce : OpeningGroup.capInt false < lim := by decide
  have hL : (0:ℝ) ≤ 1.0005 := by norm_num
  have hlen : lengthTo z.K (r.lower z) ≤ lengthTo z.K R := by unfold lengthTo; omega
  have hguard := finish_guard hce hL (OpeningGroup.cap_le false) hmax hR ha hlen hp
  have hodd : ∀ p ∈ P (r.iz/128) ++ seven, 3 ≤ p := fun _ h =>
    ((Grid.mem_P_seven hZ).mp h).2.1
  have hanti := anti_spec hL (Bool.and_eq_true _ _ |>.mp hv).2
  have h' := Covers.guarded (J:=[]) (B:=outerList (r.iz/128)) h₀ (by norm_num)
    (SpectralChen.Lanes.split hZ) hodd hc (view_valid _ hL _) hanti
    (fun p _ => shift_time hK p) (shift_sorted hZ _) hguard
    (transport_mass G hk hK hZ he hR) (by positivity) (by linarith)
  rw [← SpectralChen.Lanes.split hZ] at h'
  exact h'
theorem verified_fact99 (G : GRH) (hbound : H' ≤ 6*z.H) (hvalid : z.valid = true) (ht : checkTables z.K z.n = true)
    (hv : verified z H' = true) (ha : accept z H' (depth z) R = true)
    (hl : r.lower z ≤ R) (hp : pays (extra z.K (r.lower z)) = true)
    (hk : z.K ∣ 32) (hr : Central3.Entry r z) (hb : r.lower z < r.upper z)
    (hf : r.k z < z.n) (hi : antiCheck z.n (one r z H') = true) : Fact N r z H' :=
  ⟨verified_header hbound hvalid ht hv,verified_transfer99 G hv ha hl hp hk hr hf,hb,hf,hi⟩
end
section
open SpectralChen.Intervals.Rows.Ordered.Grid (mem_P_seven)
namespace Ordinary99
variable {N q b i j k H' : ℕ} {Z Y t X : ℝ} {z : OpeningGroup} {W : Bounds}
    (h : Ordinary99 N Z Y t i j z H' W)
include h
theorem grid_pos : 0 < z.K := h.positive
theorem base (hq : 0 < q) (hu : N.Coprime q) (hb : b ∣ q)
    (hv : ∀ p, Nat.Prime p → p ∣ q → p = b)
    (hc : ∀ p ∈ P Z ++ seven, q.Coprime p) : Base N q b (exp Z) (P Z) :=
  ⟨by have := h.geo.hn; omega, by linarith only [h.geo.low],
    exp_le_exp.mpr h.geo.zmax,P_seven_nodup _,fun _ => mem_P_seven h.geo.zmin,
    hq,hu,hb,hv,hc⟩
theorem base_one : Base N 1 1 (exp Z) (P Z) := by
  apply h.base (by decide) (by simp) (by decide)
  · exact fun p hp hd => False.elim (hp.not_dvd_one hd)
  · simp
set_option maxHeartbeats 5000000 in
theorem base_power {u : ℝ} (hq : q ∈ activeBand N (exp Z) u)
    {e : ℕ} (he : 0 < e) : Base N (q^e) q (exp Z) (P Z) := by
  obtain ⟨hq',hu⟩ := mem_filter.mp hq
  obtain ⟨_,hp,hs⟩ := mem_filter.mp (mem_filter.mp hq').1
  apply h.base (pow_pos hp.pos e) ((hp.coprime_iff_not_dvd.mpr hu).symm.pow_right _)
    (dvd_pow_self _ he.ne')
  · exact fun p hpr hd => (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hd)
  · intro p hm
    obtain ⟨hpr,_,hle⟩ := (mem_P_seven h.geo.zmin).mp hm
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hqp := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hd
    exact (hle.trans_lt hs).ne (congrArg Nat.cast hqp.symm)
set_option maxHeartbeats 5000000 in
theorem read (hb : Base N q b (exp Z) (P Z)) (hk : k*(1/(z.K:ℝ)) ≤ t - log q) :
    B .first N (exp Z) * (1-(W k).2) / q.totient ≤ TFinite.tS N (exp Z) q ∧
    TFinite.tS N (exp Z) q ≤ B .first N (exp Z) * (1+(W k).1) / q.totient := by
  have hz := h.geo.zmin
  have hmin : 7 ≤ log N * v (P Z ++ seven) := by
    have hd := SpectralChen.Intervals.Rows.Ordered.Grid.v_lower h.grh hz
    have hL := h.geo.low
    apply le_trans _ (mul_le_mul_of_nonneg_left hd (log_natCast_nonneg N))
    rw [←mul_div_assoc,le_div_iff₀ (by linarith)]
    linarith only [h.geo.zmax,hL]
  obtain ⟨hi,hc⟩ := TFlex.head99 hb h.geo.low h.group h.geo.hn h.half h.upper h.price
    (SpectralChen.Lanes.split hz) hmin h.head
  exact TFinite.prime_reading99 h.geo.hn h.geo.low h.even hb.positive hb.nodup hb.cover
    (h.transfer hb hi hc) hk
theorem index {l : ℕ} (hq : log q ≤ l*(1/(z.K:ℝ))) (hl : l ≤ j) :
    ((i-l:ℕ):ℝ)*(1/(z.K:ℝ)) ≤ t - log q := by
  have hp := h.grid_pos
  have hji : j ≤ i := by
    have hle : j/(z.K:ℝ) ≤ i/(z.K:ℝ) := by rw [h.cutoff,h.budget]; exact h.width
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).mp hle
  rw [Nat.cast_sub (hl.trans hji),sub_mul,←div_eq_mul_one_div,h.budget]
  linarith only [hq]
set_option maxHeartbeats 5000000 in
theorem marked : ∀ q ∈ activeBand N (exp Z) (exp Y),
    TFinite.tS N (exp Z) q ≤ B .first N (exp Z) * (1+(W (i-SpectralChen.Lanes.shift z.K q)).1) / ((q:ℝ)-1) := by
  intro q hq
  obtain ⟨hq',_⟩ := mem_filter.mp hq
  obtain ⟨he,hle⟩ := mem_filter.mp hq'
  have hp := (mem_filter.mp he).2.1
  have hb : Base N q q (exp Z) (P Z) := by
    simpa only [pow_one] using h.base_power hq (by decide : 0 < 1)
  have hl : SpectralChen.Lanes.shift z.K q ≤ j := (SpectralChen.Lanes.shift_le h.grid_pos hp.pos).mpr (by rwa [h.cutoff])
  have hh := (h.read hb (h.index (shift_time h.grid_pos q) hl)).2
  rwa [Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,Nat.cast_one] at hh
theorem unmarked : B .first N (exp Z) * (1-(W i).2) ≤ TFinite.tS N (exp Z) 1 := by
  have hh := (h.read h.base_one (k:=i) (by
    rw [←div_eq_mul_one_div,h.budget]; simp)).1
  simpa using hh
end Ordinary99
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem ordinary_result99 (h : Central3.Entry r z) (hgrp : 106 ≤ (z.H:ℝ)) (hn : 4 ≤ N) (he : Even N)
    (G : GRH) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128) (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (hf : Fact N r z H') :
    Ordinary99 N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z)
      (r.upper z) z H' (reading r z H') := by
  have hz := h.zmin
  have hu := (Grid.v_lower G hz).trans (Grid.v_le_V hz N)
  rw [div_le_iff₀ (by linarith : 0 < (r.iz:ℝ)/128),mul_comm] at hu
  have hgeo : Geometry99 N (r.iz/128) (r.iy/128) :=
    ⟨hn,h.low.trans ha,hz,by linarith only [h.zmax,ha],by linarith only [h.ymin,hb],
      by linarith only [h.sum,ha],hu⟩
  exact ⟨hgeo,hgrp,hprice,he,G,h.hk,hf.head,hb.trans h.hi,by linarith only [ha],
    by linarith only [h.sum,hz],h.i_eq,h.j_eq,hf.transfer⟩
end
section
open SpectralChen.Lanes
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem amount99 (G : GRH) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Central3.Entry r z) (h : Fact N r z H')
    (ho : Ordinary99 N (r.iz/128) (r.iy/128) (r.lo/256) (r.k z) (r.upper z) z H' (reading r z H')) :
    (∑ q ∈ activeBand N (exp (r.iz/128)) (exp (r.iy/128)), TFinite.tS N (exp (r.iz/128)) q)
      ≤ B .first N (exp (r.iz/128))*units (debit r z H') := by
  let s := activeBand N (exp (r.iz/128)) (exp (r.iy/128))
  let W := fun i => 1 + (reading r z H' (r.k z-i)).1
  have hB : 0 ≤ B .first N (exp (r.iz/128)) := (B_pos hn _ _).le
  have hs : ∀ p ∈ s, Nat.Prime p ∧ exp ((r.lower z:ℝ)/z.K) < (p:ℝ) ∧
      (p:ℝ) ≤ exp ((r.upper z:ℝ)/z.K) := by
    intro p hp
    obtain ⟨hp,-⟩ := mem_filter.mp hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨-,hpr,hl⟩ := mem_filter.mp hp
    rw [Row.lower,Row.upper,hr.z_eq,hr.j_eq]
    exact ⟨hpr,hl,hu⟩
  have hW : ∀ i, 0 ≤ W i := by
    intro i
    exact add_nonneg zero_le_one (view_valid _ (limit_nonneg false) (one r z H') _).1
  have hm : Monotone W := by
    intro i j hij
    have ht := anti_spec (limit_nonneg false) h.anti (Nat.sub_le_sub_left hij (r.k z))
    exact add_le_add le_rfl ht.1
  have hL : 9.875 ≤ (r.lower z:ℝ)/z.K := by rw [Row.lower,hr.z_eq]; exact hr.zmin
  have hpay := marked_bound G hk hr.hk hL h.band s hs W hW hm
  have hsum : (∑ q ∈ s, TFinite.tS N (exp (r.iz/128)) q) ≤
      B .first N (exp (r.iz/128)) * (∑ p ∈ s, W (SpectralChen.Lanes.shift z.K p) / ((p:ℝ)-1)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    rw [←mul_div_assoc]
    exact ho.marked q hq
  apply hsum.trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply hpay.trans
  unfold W
  simp_rw [level h]
  exact (charge_cost _ _ _ _ _ h.band.le).le
end
end TFlex
namespace TFinite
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
variable {N q d : ℕ} {z u Z Y : ℝ}
private lemma v99_exp_bound {x : ℝ} {a b m : ℕ}
    (hb : 0 < b) (hm : 0 < m) (ha : x = (a:ℝ)/b)
    (h : m*prec ≤ lower a b) : (m:ℝ) ≤ exp x := by
  rw [ha]
  exact (log_le_iff_le_exp (by positivity : 0 < (m:ℝ))).mp (log_bound hm hb h)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
private lemma v99_shallow (hn : 4 ≤ N) (hL : 99 ≤ log N)
    (hp : q.Prime) (hu : (q:ℝ) ≤ exp (0.18*log N)) :
    tS N z (sq q) ≤ (N:ℝ)/6*1.002 * (1/((q:ℝ)-1)-1/(q:ℝ)) := by
  rw [←Corrections.inverse_totient hp]
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases hv : q ∣ N
  · have hzero : tS N z (sq q) = 0 := by
      apply sum_eq_zero
      intro n h
      obtain ⟨hl,_,hc,_⟩ := mem_rows.mp h
      exact ite_eq_right (fun hd => tNoCommon hl hc hp
        ((dvd_pow_self q (by decide : 2 ≠ 0)).trans hd) hv)
    rw [hzero]
    positivity
  have hd : 0 < q^2 := pow_pos hp.pos 2
  have : NeZero (q^2) := ⟨hd.ne'⟩
  have hdl : ((q^2:ℕ):ℝ) ≤ exp (0.36*log N) := by
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (by positivity) hu 2).trans_eq
    rw [pow_two,←exp_add]; congr 1; ring
  have hlog : 3000*log N ≤ exp (0.14*log N) := by
    have ha : (297000:ℝ) ≤ exp 13.86 := by
      have h := v99_exp_bound (x:=13.86) (a:=1386) (b:=100) (m:=297000)
        (by decide) (by decide) (by norm_num) (by decide +kernel)
      exact_mod_cast h
    have ht := mul_le_mul ha (add_one_le_exp (0.14*log N-13.86))
      (by linarith only [hL]) (exp_pos _).le
    rw [←exp_add,add_sub_cancel] at ht
    linarith only [ht,hL]
  have hfoo : ((q^2:ℕ):ℝ)*(3000*log N) ≤ √N := by
    apply (mul_le_mul hdl hlog (by linarith only [hL]) (exp_pos _).le).trans_eq
    rw [←exp_add,show 0.36*log N + 0.14*log N = log (√N) by rw [log_sqrt hN.le]; ring,
      exp_log (by positivity)]
  have hfit : ((q^2:ℕ):ℝ) ≤ √N :=
    (le_mul_of_one_le_right (by positivity) (by linarith only [hL])).trans hfoo
  have hφ : 0 < ((q^2).totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have ht : ((q^2).totient:ℝ) ≤ ((q^2:ℕ):ℝ) := Nat.cast_le.mpr (Nat.totient_le _)
  have hnx : 16 ≤ (N:ℝ) := by
    exact_mod_cast (show 16 ≤ N by have := ChenTent.Middle.size99 hL; omega)
  have hdx : q^2 ≤ N/4 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    have ht' : (4:ℝ) ≤ √N := (Real.le_sqrt (by norm_num) hN.le).mpr (by linarith)
    have hm := mul_le_mul hfit ht' (by norm_num) (sqrt_nonneg _)
    rw [Real.mul_self_sqrt hN.le] at hm
    exact_mod_cast hm
  have hlog' : log ((q^2:ℕ):ℝ) ≤ log N/2 := by
    rw [← log_sqrt hN.le]
    exact log_le_log (by positivity) hfit
  have hp' := (TFlex.band_price99 hL hdx (by linarith only [hL]) hlog').ap_bound
    ((hp.coprime_iff_not_dvd.mpr hv).symm.pow_right _)
  have hh : √N * (0.625 * (log N/2) + 0.90) ≤ 0.002 * ((N:ℝ)/6) / (q^2).totient := by
    have hg : 0.625 * (log N/2) + 0.90 ≤ log N := by linarith only [hL]
    apply (mul_le_mul_of_nonneg_left hg (sqrt_nonneg (N:ℝ))).trans
    rw [le_div_iff₀ hφ]
    have hl := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right ht (by linarith only [hL] : 0 ≤ 3000*log N)).trans hfoo)
      (sqrt_nonneg (N:ℝ))
    rw [mul_self_sqrt hN.le] at hl
    linarith only [hl]
  apply (drop_sieve N (q^2) hn).trans
  rw [←div_eq_mul_one_div]
  rw [mul_div_assoc (0.002:ℝ)] at hh
  rw [show (N:ℝ)/6*1.002/(q^2).totient = (N:ℝ)/6/(q^2).totient*1.002 by ring]
  linarith only [(abs_le.mp hp').2,hh]
private lemma v99_tail (G : GRH) (hu : 9.875 ≤ u) (hv : u ≤ log N)
    (hN : 4 ≤ N) (s : Finset ℕ) (hs : s ⊆ outer N (exp u)) :
    (∑ q ∈ s, (1/((q:ℝ)-1)-1/(q:ℝ))) ≤ (1/u+0.003)*exp (-u) := by
  apply (Middle.initial_high G hu).square (by linarith only [hu]) hv
  intro q hq
  obtain ⟨hqN,hp,hl⟩ := mem_filter.mp (hs hq)
  rw [exp_log (by exact_mod_cast (show 0 < N by omega) : 0 < (N:ℝ))]
  exact ⟨hp,hl,Nat.cast_le.mpr (mem_range.mp hqN).le⟩
set_option maxHeartbeats 5000000 in
lemma square_layers_v99 (G : GRH) (geo : TFlex.Geometry99 N Z Y) :
    (∑ q ∈ band N (exp Z) (exp Y), tS N (exp Z) (sq q)) / 2 +
      ∑ q ∈ outer N (exp Y), tS N (exp Z) (sq q) ≤
    (N:ℝ)/6 * (0.501*(1/Z+0.003)*exp (-Z) +
      0.24*log N*exp (-(0.18*log N))) := by
  let t := 0.18*log N
  let w := fun q => tS N (exp Z) (sq q)
  have hZ : Z ≤ t := by unfold t; linarith only [geo.zmax,geo.low]
  have hY : t ≤ Y := by unfold t; linarith only [geo.ymin,geo.low]
  have ht : t ≤ log N := by unfold t; linarith only [geo.low]
  have ht' : 17.8 ≤ t := by unfold t; linarith only [geo.low]
  have hL : 0 < log N := by linarith only [geo.low]
  have hs : band N (exp Z) (exp t) ⊆ outer N (exp Z) := filter_subset _ _
  have h₁ : ∑ q ∈ band N (exp Z) (exp t), w q ≤
      (N:ℝ)/6*1.002*((1/Z+0.003)*exp (-Z)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (v99_tail G geo.zmin (hZ.trans ht) geo.hn _ hs) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun q h => v99_shallow geo.hn geo.low
      (mem_filter.mp (hs h)).2.1 (mem_filter.mp h).2
  have h₂ : ∑ q ∈ outer N (exp t), w q ≤
      (N:ℝ)*(2*log N/3)*(0.06*exp (-t)) := by
    have hm := v99_tail G (geo.zmin.trans hZ) ht geo.hn _ (Subset.refl _)
    have hfrac : 1/t+0.003 ≤ 0.06 := by
      linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<17.8) ht']
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (hm.trans (mul_le_mul_of_nonneg_right hfrac (exp_pos _).le)) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun q h => tSquare_piece geo.hn (mem_filter.mp h).2.1
  have h₃ : 0 ≤ ∑ q ∈ band N (exp t) (exp Y), w q :=
    sum_nonneg fun _ _ => tS_nonneg geo.hn _
  change (∑ q ∈ band N (exp Z) (exp Y), w q) / 2 + ∑ q ∈ outer N (exp Y), w q ≤
    (N:ℝ)/6 * (0.501*(1/Z+0.003)*exp (-Z)+0.24*log N*exp (-t))
  have hzt := Corrections.split_outer N (exp_le_exp.mpr hZ) w
  have hty := Corrections.split_outer N (exp_le_exp.mpr hY) w
  have hzy := Corrections.split_outer N (exp_le_exp.mpr (hZ.trans hY)) w
  linarith only [h₁,h₂,h₃,hzt,hty,hzy]
set_option maxHeartbeats 5000000 in
private lemma v99_inner {Z₀ a : ℝ} (geo : TFlex.Geometry99 N Z Y) (hz : Z₀ ≤ Z)
    (hz₀ : 0 ≤ Z₀) (ha : 0 ≤ a)
    (h : 0.501*(1+0.003*Z₀) ≤ a*0.738*exp Z₀) :
    0.501*(1/Z+0.003)*exp (-Z) ≤ a*V N (exp Z) := by
  have hh := mul_le_mul h (add_one_le_exp (Z-Z₀))
    (by linarith only [hz]) (by positivity)
  rw [mul_assoc (a*0.738),←exp_add,add_sub_cancel] at hh
  have hm := mul_le_mul_of_nonneg_left geo.density (by positivity : 0 ≤ a*exp Z)
  have hZ : 0 < Z := by linarith only [geo.zmin]
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ hZ
  rw [show Z*(0.501*(1/Z+0.003))=0.501*(1+0.003*Z) by field_simp]
  linarith only [hm,hh,hz,mul_nonneg hz₀ (sub_nonneg.mpr hz)]
set_option maxHeartbeats 5000000 in
private lemma v99_outer {L b : ℝ} (geo : TFlex.Geometry99 N Z Y)
    (hl : L ≤ log N) (hl₀ : 12 ≤ L) (hb : 0 ≤ b)
    (h : 0.24*L^2 ≤ b*7.38*exp (0.18*L)) :
    0.24*log N*exp (-(0.18*log N)) ≤ b*V N (exp Z) := by
  have hL : 0 < L := by linarith only [hl₀]
  have hN : 0 < log N := hL.trans_le hl
  have hx : log N / L ≤ exp (0.09*(log N-L)) := by
    apply le_trans _ (add_one_le_exp _)
    rw [div_le_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_right hl₀ (sub_nonneg.mpr hl),hl]
  have hh := mul_le_mul h (pow_le_pow_left₀ (by positivity) hx 2)
    (by positivity) (by positivity)
  rw [show 0.24*L^2*(log N/L)^2 = 0.24*(log N)^2 by field_simp,
    mul_assoc (b*7.38),pow_two (exp _),←exp_add,←exp_add,
    show 0.18*L+(0.09*(log N-L)+0.09*(log N-L)) = 0.18*log N by ring] at hh
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_left _ hN
  linarith only [hh,mul_le_mul_of_nonneg_left geo.unit
    (by positivity : 0 ≤ b*exp (0.18*log N))]
theorem v99Cost (G : GRH) (geo : TFlex.Geometry99 N Z Y)
    {L Z₀ a b : ℝ} (hl : L ≤ log N) (hz : Z₀ ≤ Z) (hl₀ : 12 ≤ L)
    (hz₀ : 0 ≤ Z₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0.501*(1+0.003*Z₀) ≤ a*0.738*exp Z₀)
    (hq : 0.24*L^2 ≤ b*7.38*exp (0.18*L)) :
    (∑ q ∈ band N (exp Z) (exp Y), tS N (exp Z) (sq q)) / 2 +
      ∑ q ∈ outer N (exp Y), tS N (exp Z) (sq q) ≤ (a+b)*B .first N (exp Z) := by
  apply (square_layers_v99 G geo).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (v99_inner geo hz hz₀ ha hp) (v99_outer geo hl hl₀ hb hq)) (by positivity)).trans_eq
  unfold B
  ring
end TFinite
namespace TFlex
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
open SpectralChen.Lanes
variable {r : Row} {z : OpeningGroup} {N H' : ℕ}
set_option maxHeartbeats 5000000 in
theorem ordinary_book_v2_precise99 {L Z₀ c d : ℝ} (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Central3.Entry r z) (hgrp : 106 ≤ (z.H:ℝ)) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hl : L ≤ log N) (hz : Z₀ ≤ (r.iz:ℝ)/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H')
    (hl₀ : 12 ≤ L) (hz₀ : 0 ≤ Z₀) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hp : 0.501*(1+0.003*Z₀) ≤ c*0.738*exp Z₀)
    (hq : 0.24*L^2 ≤ d*7.38*exp (0.18*L)) :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + (c+d)) := by
  intro b
  have hh := ordinary_result99 hr hgrp hn he G ha hb hprice h
  have hsum := amount99 G hn hk hr h hh
  have h₀ : 0 ≤ b := (B_pos hn _ _).le
  have heq : (reading r z H' (r.k z)).2 ≤ val (minus r z H') := by
    rw [minus,fetch_lane,reading,view_at _ _ (show r.k z < z.n from h.fits)]
    exact min_le_right _ _
  constructor
  · apply le_trans _ hh.unmarked
    exact mul_le_mul_of_nonneg_left (by linarith only [heq]) h₀
  · rw [TFinite.tDebit,TFinite.t_active]
    unfold b
    linarith only [hsum,TFinite.v99Cost G hh.geo hl hz hl₀ hz₀ hc hd hp hq]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem ordinary_book_v2_99 (G : GRH) (he : Even N) (hn : 4 ≤ N) (hk : z.K ∣ 32)
    (hr : Central3.Entry r z) (hgrp : 106 ≤ (z.H:ℝ)) (ha : r.lo/128 ≤ log N) (hb : log N ≤ r.hi/128)
    (hprice : 2.4125*(z.H:ℝ)+2.3 ≤ H') (h : Fact N r z H') :
    let b := B .first N (exp (r.iz/128))
    b*(1 - val (minus r z H')) ≤ TFinite.tS N (exp (r.iz/128)) 1 ∧
    TFinite.tDebit N (exp (r.iz/128)) (exp (r.iy/128))
      ≤ b*(units (debit r z H')/2 + 0.000043) := by
  rw [show (0.000043:ℝ) = 0.0000364+0.0000066 by norm_num]
  apply ordinary_book_v2_precise99 (L:=99) (Z₀:=9.875) (c:=0.0000364) (d:=0.0000066) G he hn hk hr hgrp ha hb
    (ordinary_result99 hr hgrp hn he G ha hb hprice h).geo.low hr.zmin hprice h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h₁ := TFinite.v99_exp_bound (x:=9.875) (a:=9875) (b:=1000) (m:=19438)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₁]
  · have h₂ := TFinite.v99_exp_bound (x:=0.18*99) (a:=1782) (b:=100) (m:=54800000)
      (by decide) (by decide) (by norm_num) (by decide +kernel)
    linarith only [h₂]
end TFlex
end Packets.HalfLine
namespace Reciprocal.S09.Inset
namespace InsetExtend150
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨150,152,32,2433,1557344751144715,6305039478318696,6144,256,5328730941332315,39154567541⟩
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
def p280:CPX p:=by
 have h:=prep p256 24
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
def q546:CPX q:=by
 have h:=prep q544 2
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 12 19200 0x1802b801802b701002b700802b601002b601002b50100ab401002b400802b301002b300802b201002b2
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 433 699 true block0 :=
  restart p256.ok q512.ok (by decide +kernel)
def block1:=openRows 3 19384 0x1802bb01802ba01802b9
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 433 699 true block1 :=
  restart p256.ok q544.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 433 699 true table = true :=
  (b0.join b1).entire p280.ok q546.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end InsetExtend150
namespace InsetExtend152
open SpectralChen.Lanes SpectralChen.Resolvent.Finite
open SignedReflection.Reciprocal.S09.Near (Item)
def setup : OpeningGroup := ⟨152,155,32,2481,1557344751144715,6305039478318696,6225,256,5328730941332315,33425328749⟩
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
def p289:CPX p:=by
 have h:=prep p288 1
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
def q561:CPX q:=by
 have h:=prep q544 17
 conv at h=>congr <;> whnf
 exact snap h (by decide +kernel)
def block0:=openRows 13 19456 0x2802c701802c601802c502002c401802c301802c201802c101802c001802bf01802be01802bd01002bc00802bc
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b0 : RowsOK setup 442 714 true block0 :=
  restart p256.ok q544.ok (by decide +kernel)
def block1:=openRows 2 19768 0x2802ca02002c9
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem b1 : RowsOK setup 442 714 true block1 :=
  restart p288.ok q544.ok (by decide +kernel)
def table := (block0 ++ block1)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
theorem verified : validBook setup 442 714 true table = true :=
  (b0.join b1).entire p289.ok q561.ok
    (by decide +kernel) hv hc hc' (by decide +kernel)
end InsetExtend152
end Reciprocal.S09.Inset
end SignedReflection
end
