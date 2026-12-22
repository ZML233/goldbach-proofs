import Conjectures.Goldbach.ZwsAllSpectral.PartC09
import Conjectures.Goldbach.ZwsAllSpectral.PartD04

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- CutKernelPrimeExtra -/
section
namespace ChenLoghat.Dyn
theorem ap_cut_69 : Cut ((69:ℝ)/16) 74 := by
  simpa only [Nat.cast_ofNat] using
    (exp_cut (a:=69) (b:=16) (n:=74) (by decide +kernel))
end ChenLoghat.Dyn
end

/- LoghatMidCore -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (Atom atomBand atomBand_iff atomBand_nodup mask oddList Cut Ticket)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat.Wide (Cover)
open Bounds (Band)
namespace BlockData
variable {j : BlockData}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def specification (j : BlockData) : Prop :=
  20 ≤ j.k ∧ j.k < j.first ∧ j.first ≤ j.U ∧ j.U ≤ 524288 ∧
  (∀ i : Fin (j.first-j.k), (j.k+i.val).Prime → j.k+i.val ≤ j.k) ∧
    j.x.U = j.U ∧ j.r.tick = j.x.k ∧ 960 ≤ j.x.u
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
instance : Decidable j.specification := by unfold specification; infer_instance
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Ready (j : BlockData) : Prop where
  ok : j.specification
  cut : Cut j.band.Z j.k
namespace Ready
variable (h : j.Ready)
include h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma size : j.U ≤ 524288 := h.ok.2.2.2.1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma span : j.k ≤ j.U := h.ok.2.1.le.trans h.ok.2.2.1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma minimum : 20 ≤ (exp j.band.Z) := by
  exact (show (20:ℝ) ≤ j.k by exact_mod_cast h.ok.1).trans h.cut.1.le
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma first_le (hp : p.Prime) (hz : exp j.band.Z < p) : j.first ≤ p := by
  have hk : j.k < p := lt_of_not_ge (fun h₀ => hz.not_ge (h.cut.le.mpr h₀))
  by_contra! hh
  have hx := h.ok.2.2.2.2.1 ⟨p-j.k,by omega⟩
  simp only [Nat.add_sub_of_le hk.le] at hx
  exact hk.not_ge (hx hp)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma total : ∀ p, p ∈ j.band.P ↔ p.Prime ∧ 3 ≤ p ∧ 7 < p ∧ p ≤ j.U := by
  intro p
  change p ∈ segment j.k j.U ++ segment 7 j.k ↔ _
  rw [List.mem_append,segment,segment,atomBand_iff h.size,atomBand_iff (h.span.trans h.size)]
  have := h.ok.1
  have := h.span
  constructor
  · rintro (⟨ha,hb,hc,hd⟩|⟨ha,hb,hc,hd⟩) <;> exact ⟨ha,hb,by omega,by omega⟩
  rintro ⟨ha,hb,hc,hd⟩
  rcases le_or_gt p j.k with hk|hk
  · exact Or.inr ⟨ha,hb,hc,hk⟩
  exact Or.inl ⟨ha,hb,hk,hd⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma all_distinct : j.band.P.Nodup := by
  refine List.nodup_append.mpr ⟨atomBand_nodup _ _,atomBand_nodup _ _,?_⟩
  intro p hp q hq he
  have hp' := (atomBand_iff h.size).mp hp
  have hq' := (atomBand_iff (h.span.trans h.size)).mp hq
  omega
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma m_outer : j.band.P.toFinset = mask (atomBand 7 j.U) := by
  ext p
  rw [List.mem_toFinset,h.total,mask,List.mem_toFinset,atomBand_iff h.size]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma inner : Cover (exp j.band.Z) (j.band.inside ++ smallBase.base) := by
  have hi := h.span.trans h.size
  have hb (p : ℕ) : p ∈ smallBase.base ↔ p.Prime ∧ 3 ≤ p ∧ p ≤ 7 := by
    by_cases he : p ≤ 7
    · interval_cases p <;> norm_num [smallBase]
    simp [smallBase,he]
    omega
  constructor
  · refine List.nodup_append.mpr ⟨atomBand_nodup _ _,by decide,?_⟩
    intro p hp q hq eq
    have := (atomBand_iff hi).mp hp
    have := (hb _).mp hq
    omega
  intro p
  change p ∈ segment 7 j.k ++ smallBase.base ↔ _
  rw [List.mem_append,segment,atomBand_iff hi,hb,h.cut.le]
  have := h.ok.1
  constructor
  · rintro (⟨ha,hb,_,hd⟩|⟨ha,hb,hd⟩) <;> exact ⟨ha,hb,by omega⟩
  rintro ⟨ha,hb,hc⟩
  rcases le_or_gt p 7 with hp|hp
  · exact Or.inr ⟨ha,hb,hp⟩
  exact Or.inl ⟨ha,hb,hp,hc⟩
end Ready
end BlockData
open ChenLoghat.Dyn (unit57 read57 NatJet NatLoad Ticket Jet)
open ChenLoghat (rho)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {M : ℝ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def solvent (j : BlockData) : Prop :=
  smallBase.reads j.r ∧ 0 ≤ j.raw ∧
  ratio j.witness.m ≤ ratio j.vi * ((j.coeff:ℚ)/100000) ∧
  j.band.gainQ * (3*((j.x.hi:ℚ)/64)/2 * (1/6) * 2.42) * j.raw ≤ ratio j.vi * j.error
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
instance (j : BlockData) : Decidable j.solvent := by unfold solvent; infer_instance
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma Ready.gain (h : j.Ready) : 1 ≤ j.band.gain := by
  have h₁ : (20:ℝ) < j.band.first := by
    exact_mod_cast (show 20 < j.band.first from h.ok.1.trans_lt h.ok.2.1)
  unfold Band.gain Band.gainQ
  push_cast
  rw [le_div_iff₀ (by linarith)]
  linarith
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem intake (f : j.solvent) (hi : read57 j.vi ≤ v j.band.inside) (hm : 0 ≤ M)
    (hp : j.band.gain * principalOrdered c N ∅ ≤ M) :
    j.band.gain * (j.witness.val.m * principalOrdered c N ∅) ≤
      v j.band.inside * (((j.coeff:ℝ)/100000)*M) := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr f.2.2.1
  rw [ratio_cast,Rat.cast_mul,ratio_cast] at hh
  push_cast at hh
  have h₀ := mul_le_mul_of_nonneg_right hi (show (0:ℝ) ≤ j.coeff/100000 by positivity)
  rw [mul_left_comm j.band.gain j.witness.val.m,←mul_assoc (v j.band.inside)]
  exact (mul_le_mul_of_nonneg_left hp (ChenLoghat.Dyn.read_nn _)).trans
    (mul_le_mul_of_nonneg_right (hh.trans h₀) hm)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem release_fee (f : j.solvent) (hi : read57 j.vi ≤ v j.band.inside) (hn : 0 < N)
    (hg : 1 ≤ j.band.gain) (hb : c.b ≤ (j.x.hi:ℝ)/64) :
    j.band.gain * ChenLoghat.Dyn.dot (pricing (multiplier c (log N)) (smallBase.X j.r)
      (smallBase.Y j.r)) j.witness.val.e ≤ v j.band.inside * (j.error * rho N) := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr f.2.2.2
  rw [Rat.cast_mul,Rat.cast_mul j.band.gainQ,← Band.gain,Rat.cast_mul (ratio j.vi),ratio_cast] at hh
  norm_num at hh
  have he : exp (-(log N)/2) = rho N/6 := by
    rw [neg_div,exp_neg,exp_half,exp_log (by positivity),rho]
    ring
  have hfee : (0:ℝ) ≤ j.raw := by exact_mod_cast f.2.1
  have hr : 0 ≤ rho N := by unfold rho; positivity
  have hgain := zero_le_one.trans hg
  have h₁ := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) j.error)
  rw [raw_eq,multiplier,he]
  have hh' := mul_le_mul_of_nonneg_right (hh.trans h₁) hr
  linarith only [hh',mul_le_mul_of_nonneg_right hb
    (mul_nonneg (mul_nonneg hgain hr) hfee)]
end BlockData
open ChenLoghat.Dyn (read57 Ticket atomBand_iff atomBand_nodup v_atomBand mask atomBand)
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat (rho hS inactiveMark)
open ChenLoghat.Blend (flow1 shortPrimes charge ramp)
open ChenLoghat.WindowWide (kernel)
open SignedReflection.Targets (GRH)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {d n : ℕ} {a : Cell}
namespace Ready
variable (h : j.Ready)
include h in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma three : ∀ p ∈ j.band.P,3 ≤ p := by
  intro p hp
  exact ((h.total p).mp hp).2.1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
def screen (h : j.Ready) (a : Cell) : Board where
  window := a
  origin := j.band.Z
  endpoint := j.band.stop
  gain := fun p => Min.min 1 (adjust j.band.P p / j.band.gain)
  valid q := ⟨le_min zero_le_one
    (div_nonneg (zero_le_one.trans (adjust_at_least h.three q)) (zero_le_one.trans h.gain)),
    min_le_left _ _⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma normalize (hp : q ∈ (h.screen a).short N) :
    j.band.gain * (h.screen a).gain q = adjust j.band.P q := by
  have hi : j.first ≤ q := h.first_le ((h.screen a).short_prime _ _ hp)
    (mem_filter.mp (mem_filter.mp hp).1).2.2
  have hg := zero_lt_one.trans_le h.gain
  have hu : adjust j.band.P q ≤ j.band.gain := by
    refine adjust_bound h.three h.gain fun _ => ?_
    have h₁ : (j.band.first:ℝ) ≤ q := by
      exact_mod_cast (show j.band.first ≤ q from hi)
    have h₂ : (20:ℝ) < j.band.first := by
      exact_mod_cast (show 20 < j.band.first from h.ok.1.trans_lt h.ok.2.1)
    unfold Band.gain Band.gainQ
    push_cast
    have h₃ : 0 < (j.band.first:ℝ)-2 := by linarith only [h₂]
    rw [div_sub_one h₃.ne',div_mul_eq_mul_div,le_div_iff₀ h₃]
    linarith only [h₁]
  change j.band.gain * Min.min 1 (adjust j.band.P q / j.band.gain) = _
  rw [min_eq_right ((div_le_one hg).mpr hu),mul_div_cancel₀ _ hg.ne']
include h
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma width (x : j.band.Step N d) : (1000000:ℝ) ≤ exp (x.pane.Y - x.pane.h) := by
  have hw : (960:ℝ) ≤ j.band.x.u := by
    exact_mod_cast (show 960 ≤ j.band.x.u from h.ok.2.2.2.2.2.2.2)
  have hx := log_bound (a:=15) (b:=1) (x:=1000000) (by decide) (by decide) (by decide +kernel)
  norm_num at hx
  rw [x.low,←log_le_iff_le_exp (by norm_num)]
  linarith only [hx,hw]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma setup (x : j.band.Step N d) :
    Setup (h.screen x.pane) N smallBase.S j.band.P j.U j.band.gain := by
  have h₂ := h.ok.1
  have h₃ := h.span
  have h₄ := h.size
  refine ⟨h.all_distinct,?_,?_,?_,?_,h.gain,fun _ hp => h.normalize hp⟩
  · intro p hp
    obtain ⟨hs,hk,hp,hd⟩ := (h.total _).mp hp
    refine ⟨hs,hk,hd,?_⟩
    simp [Family.S,smallBase]
    omega
  · intro p hp
    have hu : p ≤ 7 := by
      simp [Family.S,smallBase] at hp
      omega
    have hh := smallBase.primes p (List.mem_toFinset.mp hp)
    have hk : p ≤ j.k := by omega
    exact ⟨hh.1,hh.2,hk.trans h₃,h.cut.le.mpr hk⟩
  · exact le_trans (by exact_mod_cast (show j.U ≤ 1000000 by omega)) (h.width x)
  have hx := log_bound (a:=16) (b:=1) (x:=2097152) (by decide) (by decide) (by decide +kernel)
  norm_num at hx
  have hn := x.size
  have hN : (2097152:ℝ) ≤ N := (log_le_log_iff (by norm_num) (by positivity)).mp
    (by linarith only [hx,x.lower])
  have hN' : 2097152 ≤ N := by exact_mod_cast hN
  omega
end Ready
end BlockData
end Second.Frames.Window.Deep
end
end

/- LoghatMidSquares -/
section
namespace ChenLoghat.Wide.Allowance.SquareSum
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem centered69 : RangeBill 276 690 23899237 := by
  unfold RangeBill
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem centered76 : RangeBill 304 690 13912602 := by
  unfold RangeBill
  decide +kernel
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 65536 in
theorem centered84 : RangeBill 336 690 8606155 := by
  unfold RangeBill
  decide +kernel
end ChenLoghat.Wide.Allowance.SquareSum
end

/- LoghatMidBound -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (read57 Ticket atomBand_iff atomBand_nodup v_atomBand mask atomBand)
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat (rho hS inactiveMark)
open ChenLoghat.Blend (flow1 shortPrimes charge ramp)
open ChenLoghat.WindowWide (kernel)
open SignedReflection.Targets (GRH)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {d n : ℕ} {a : Cell}
open SignedReflection.Reciprocal.Micro.Joint.Beam (Checked)
open ChenLoghat.Blend (flow1_nonneg shadow)
open ChenLoghat.WindowWide (kernel_nonneg)
namespace Ready
variable (h : j.Ready) (x : j.band.Step N d)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma rate (hp : q ∈ (h.screen a).short N) :
    adjust j.band.P q = if q ≤ j.x.U then ((q:ℝ)-1)/((q:ℝ)-2) else 1 := by
  have hq := (h.screen a).short_prime N q hp
  have hi := h.first_le hq (mem_filter.mp (mem_filter.mp hp).1).2.2
  have ht := h.ok.1
  have hj := h.ok.2.1
  have he : q ∈ j.band.P ↔ q ≤ j.x.U := by
    rw [h.total,show j.x.U = j.U from h.ok.2.2.2.2.2.1]
    exact ⟨fun h => h.2.2.2,fun h => ⟨hq,by omega,by omega,h⟩⟩
  simp only [adjust,he]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma balance (a : Cell) (N : ℕ) :
    j.band.gain*((h.screen a).L N (fun _ => 1)/((N:ℝ)/6)) =
    1.5*a.b/N * (∑ q ∈ (h.screen a).short N,
      adjust j.band.P q * flow1 a q (fun m => kernel a.b ((m:ℝ)/N))) := by
  rw [Board.expand,sum_div,mul_sum,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← h.normalize hp]
  change j.band.gain*((h.screen a).gain p * flow1 a p (shadow a N (fun _ => 1))/((N:ℝ)/6)) = _
  simp only [ChenLoghat.Blend.flow1,ChenLoghat.Blend.shadow,mul_one,mul_sum,sum_div]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma primary (g : GRH) (hv : j.x.VerifiedDepth)
    (hc : ∃ n : ℕ, Checked j.x.C j.x.low j.x.high n) :
    j.band.gain * principalOrdered (h.screen x.pane) N ∅ ≤ j.band.price d := by
  obtain ⟨k,hk⟩ := hc
  have hn := x.size
  refine (mul_le_mul_of_nonneg_left (principalOrdered_le (h.screen x.pane) N ∅ le_rfl)
    (zero_le_one.trans h.gain)).trans ?_
  rw [h.balance]
  exact hv.primary hk g (by omega) x.pane x.follows x.start x.stop le_rfl x.hi x.lo
    (adjust j.band.P) (fun _ hq => h.rate (N:=N) (a:=x.pane) hq)
include h x
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma marks : j.band.outside.toFinset ⊆ outer N (exp j.band.Z) ∧
    ∀ q ∈ j.band.outside.toFinset, log q ≤ x.pane.Y-x.pane.h := by
  have hq (q : ℕ) (hq : q ∈ j.band.outside.toFinset) :
      q.Prime ∧ 3 ≤ q ∧ j.k < q ∧ q ≤ j.U :=
    (atomBand_iff h.size).mp (List.mem_toFinset.mp hq)
  constructor
  · intro p hp
    obtain ⟨h₁,_,h₂,h₃⟩ := hq p hp
    have := (h.setup x).limit
    have := h.ok.1
    have := h.span
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h₁,
      lt_of_not_ge (fun hh => h₂.not_ge (h.cut.le.mp hh))⟩
  intro p hp
  obtain ⟨h₁,_,_,h₂⟩ := hq p hp
  exact (log_le_iff_le_exp (Nat.cast_pos.mpr h₁.pos)).mpr
    ((Nat.cast_le.mpr h₂).trans (h.setup x).cut)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma cutoff :
    1 ≤ exp j.band.Z ∧ exp j.band.Z ≤ exp (x.pane.Y-x.pane.h) ∧
    3*(N:ℝ)/4 ≤ exp j.band.Z * exp (x.pane.Y-x.pane.h)^3 := by
  rw [x.low]
  have hn : 0 < N := by have := x.size; omega
  refine ⟨by linarith only [h.minimum],exp_le_exp.mpr x.ok.cutoff,?_⟩
  rw [←exp_nat_mul,←exp_add,←log_le_iff_le_exp (by positivity),
    log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast
  linarith only [log_three_lt_d9,log_two_gt_d9,x.ok.final,x.hi,x.ceiling]
end Ready
end BlockData
open ChenLoghat.Dyn (read57 Ticket atomBand_iff atomBand_nodup v_atomBand mask atomBand)
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat (rho hS inactiveMark)
open ChenLoghat.Blend (flow1 shortPrimes charge ramp)
open ChenLoghat.WindowWide (kernel)
open SignedReflection.Targets (GRH)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {d n : ℕ} {a : Cell}
open SignedReflection.Reciprocal.Micro.Joint.Beam (Checked)
open SpectralChen.Intervals.Fourier (mass spacing)
open ChenLoghat.Dyn (Spectral)
open Bounds.Band (Step)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Tracked (j : BlockData) : Prop where
  ok : j.Ready
  solvent : j.solvent
  inner : read57 j.vi ≤ (∏ p ∈ mask (atomBand 7 j.k),(1-g p))
  outer : read57 j.vo ≤ (∏ p ∈ mask (atomBand j.k j.U),(1-g p))
  policy : Spectral (mask (atomBand 7 j.U)) j.witness.val
  prices : j.x.VerifiedDepth
  beam : ∃ n : ℕ, Checked j.x.C j.x.low j.x.high n
  kernel : ∀ c : Cell, GRH → c.Y = j.band.y → c.h = j.band.h → c.hi ≤ j.band.peak → c.Y ≤ c.U →
    ∀ d : ℕ, c.T5 d (j.r.H:ℝ) (j.r.C:ℝ)
  mass_le : GRH → ∀ N : ℕ, SpectralChen.Intervals.Fourier.mass (shortPrimes N j.band.Z j.band.stop) ≤ (j.r.S:ℝ)
  spacing_le : GRH → ∀ N : ℕ, spacing (shortPrimes N j.band.Z j.band.stop) ⌊exp j.band.stop⌋₊ ≤
    (j.r.T:ℝ)*exp j.band.stop
namespace Tracked
variable (f : j.Tracked) (x : j.band.Step N d)
include f
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma location : j.band.stop = (j.r.endLog:ℝ) := by
  change (j.x.k:ℝ)/64 = _
  unfold ShortBesselRow.endLog
  rw [f.ok.ok.2.2.2.2.2.2.1]
  push_cast
  rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma inner_value : read57 j.vi ≤ v j.band.inside := by
  change read57 j.vi ≤ v ((atomBand 7 j.k).map ChenLoghat.Dyn.Atom.p)
  rw [v_atomBand]
  exact f.inner
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma outer_value : read57 j.vo ≤ v j.band.outside := by
  change read57 j.vo ≤ v ((atomBand j.k j.U).map ChenLoghat.Dyn.Atom.p)
  rw [v_atomBand]
  exact f.outer
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem total (g : GRH) :
    j.band.gain * eval (f.ok.screen x.pane) N smallBase.S (fun n => kept N n j.band.P) ≤
      v j.band.inside * j.band.due N d := by
  have hn : 0 < N := by have := x.size; omega
  let w := f.ok.screen x.pane
  have hu : 1 ≤ j.U := by have := f.ok.ok.1; have := f.ok.span; omega
  have hs := f.ok.setup x
  have h₂ : 2 ≤ w.z := le_trans (by norm_num : (2:ℝ) ≤ 20) f.ok.minimum
  have hr := f.solvent.1
  have hf := smallBase.known_shelf (c:=w) (r:=j.r) (a:=log N) (N:=N) hr hn h₂ (le_refl _)
    (f.kernel x.pane g rfl rfl x.central.1 x.central.2) (f.mass_le g N) (f.spacing_le g N)
  have hh : w.endpoint = (j.r.endLog:ℝ) := f.location
  have hM : 0 ≤ j.band.price d := by unfold Band.price; positivity
  have hb : w.b ≤ (j.x.hi:ℝ)/64 := div_le_div_of_nonneg_right x.ceiling (by norm_num)
  have hx : SpectralRow j.band.P.toFinset j.witness.val := by
    rw [f.ok.m_outer]
    exact f.policy
  have hv := hx.estimate hs hn hr hf hu hh
  refine (mul_le_mul_of_nonneg_left hv (zero_le_one.trans f.ok.gain)).trans ?_
  rw [mul_add,Band.due,Band.value,mul_add]
  exact add_le_add (intake f.solvent f.inner_value hM (f.ok.primary x g f.prices f.beam))
    (release_fee f.solvent f.inner_value hn f.ok.gain hb)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem direct (g : GRH) (hu : 2*j.band.due N d ≤ read57 j.vo)
    (ht : (j.x.hi:ℝ)/64 - 0.287 - 2*((j.x.u:ℝ)/64) ≤ j.band.stop) :
    charge N (exp j.band.Z) (ramp x.pane) ≤ B .first N (exp j.band.Z) *
      (j.band.due N d + inactiveMark N j.band.outside.toFinset/2) := by
  have hs := f.ok.setup x
  have hr := x.region ht
  have hx := hr.local_bound
    (K:=liveBill (f.ok.screen x.pane) N smallBase.S j.band.P)
    (fun q _ n => liveBill_nonneg hs q n)
    (fun _ ht _ hq _ hr' _ hs' => covers hs hr.upper ht hq hr' hs')
  exact hx.trans (calibrated_live (a:=f.ok.screen x.pane) (N:=N) (K:=smallBase.base)
    (I:=j.band.inside) (D:=j.band.outside) (E:=j.band.due N d) (U:=j.U)
    (cap:=j.band.gain) (by have := x.size;omega) hs f.ok.inner.nodup f.ok.inner.exact_mask
      (hu.trans f.outer_value) (f.total x g))
end Tracked
end BlockData
end Second.Frames.Window.Deep
end
end
