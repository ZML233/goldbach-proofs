import Conjectures.Goldbach.ZwsEffective.Adjust
import Conjectures.Goldbach.ZwsEffective.Count

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- LoghatMidFund -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open SpectralChen.Intervals.Rows.Quadratic.Local
open SpectralChen.Resolvent
open scoped Classical
variable {N p q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board}
open ChenLoghat (Uniform theta tower hS hS_inactive start_size rho)
open ChenLoghat.Wide (Cover large_upper unused_plain unused_marked gross_eq)
open ChenLoghat.Wide.Allowance (Line)
open ChenLoghat.Dyn (Ticket Lower Upper read57)
variable {m n : ℕ} {z : ℝ} {x : Ticket} {lo hi a d' : ℕ}
open ChenLoghat.Dyn (CenterPlain)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem Centered.pays {t : Line} (F : Cover z P)
    (h : CenterPlain P.toFinset true x.val)
    (hc : Upper lo x t.base t.slope t.cost)
    (hv : read57 lo ≤ v P) : t.pays z := by
  intro N q m hl hz hp hq hzq ha he
  have hn := start_size hl
  have hm : 11 ≤ m := by rcases he with rfl|rfl <;> nlinarith
  by_cases hu : N.Coprime m
  · have hdiv : q ∣ m := by rcases he with e|e <;> simp [e]
    have hw := real_center (unused_marked hl hz hp hq ha he hu) (by omega) F
      (marked_prime F hp hzq he) h
    simp only [ChenLoghat.Dyn.sign,↓reduceIte,one_mul] at hw
    obtain ⟨h₁,h₂,h₃⟩ := hc.real hv
    have hM := mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ (N:ℝ)/6/m.totient by positivity)
    have hW : (0.4583*log m + -0.37)*(x.val.e false).a + 0.4583*(x.val.e false).b ≤
        v P * (((t.slope:ℝ)*log m+t.cost)/10000000000) := by
      linarith only [mul_le_mul_of_nonneg_right h₂ (log_natCast_nonneg m),h₃]
    apply (large_upper hl hz hdiv F (List.Subset.refl P)).trans
    apply le_of_mul_le_mul_left _ (retain_strict F N)
    rw [balance_normal F (by omega)]
    refine (sub_le_iff_le_add'.mp hw).trans (add_le_add (hM.trans_eq ?_)
      (mul_le_mul_of_nonneg_left hW (sqrt_nonneg (N:ℝ))))
    ring
  rw [hS_inactive hu]
  apply mul_nonneg (B_pos (by omega) _ _).le
  have := log_natCast_nonneg m
  unfold rho
  positivity
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem Centered.gross (F : Cover z P)
    (h : CenterPlain P.toFinset false x.val)
    (hc : Lower lo hi x a d') (hl : read57 lo ≤ v P) (hu : v P ≤ read57 hi)
    (he : Even N) (hL : 21 ≤ log N) (hz : z ≤ exp (log N/8)) :
    B .first N z * ((a:ℝ)/1000000 - rho N * d') ≤ hS N z 1 := by
  have hn := start_size hL
  have hw := real_center (unused_plain hL hz) (by decide) F (fun _ _ => Nat.coprime_one_left _) h
  norm_num only [ChenLoghat.Dyn.sign,Bool.false_eq_true,ite_false,neg_one_mul,
    Nat.totient_one,Nat.cast_one,div_one,log_one,mul_zero,zero_add] at hw
  obtain ⟨h₁,h₂⟩ := hc.real hl hu
  have ht := retain_one N (I:=P) (fun p hp => ((F.exact_mask p).mp hp).2.1)
  apply le_trans _ (ChenLoghat.Wide.Mixed.broad_lower_half F he hn hL)
  apply le_of_mul_le_mul_left _ (retain_strict F N)
  rw [sub_eq_add_neg, ← mul_neg, balance_normal F (by omega)]
  linarith only [hw,mul_le_mul_of_nonneg_right h₁ (show (0:ℝ) ≤ (N:ℝ)/6 by positivity),
    mul_le_mul_of_nonneg_left h₂ (sqrt_nonneg (N:ℝ)),
    mul_le_mul_of_nonneg_right ht (sqrt_nonneg (N:ℝ))]
open ChenLoghat.Dyn (read57 Ticket atomBand_iff atomBand_nodup v_atomBand mask atomBand)
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat (rho hS inactiveMark)
open ChenLoghat.Blend (flow1 shortPrimes charge ramp)
open ChenLoghat.WindowWide (kernel)
open SignedReflection.Targets (GRH)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {d n : ℕ} {a : Cell}
open ChenLoghat.Dyn (CenterPlain Spectral oddList Upper Lower)
open ChenLoghat.Wide.Allowance (Plan Good)
open ChenLoghat.Wide (Cover)
open SpectralChen.Resolvent (v g)
variable {w : Plan} {lo hi G R : ℕ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma Ready.mask_base (h : j.Ready) :
    (j.band.inside ++ smallBase.base).toFinset = mask (oddList j.k) := by
  ext p
  rw [List.mem_toFinset,h.inner.exact_mask,h.cut.le,mask,List.mem_toFinset,
    ChenLoghat.Dyn.oddList_mem (h.span.trans h.size)]
  tauto
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma Ready.base_value (h : j.Ready) :
    v (j.band.inside ++ smallBase.base) = ∏ p ∈ mask (oddList j.k), (1-g p) := by
  rw [← product_miss h.inner.nodup,h.mask_base]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Schedules (j : BlockData) (w : Plan) (lo hi : ℕ) : Prop where
  ok : j.Ready
  head : w.first = j.first
  volume : read57 lo ≤ (∏ p ∈ mask (oddList j.k),(1-g p)) ∧
    (∏ p ∈ mask (oddList j.k),(1-g p)) ≤ read57 hi
  bids : ∀ i : ℕ, ∃ x : Ticket, CenterPlain (mask (oddList j.k)) true x.val ∧
    Upper lo x (w.menu i).base (w.menu i).slope (w.menu i).cost
namespace Schedules
variable (f : Schedules j w lo hi)
include f
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma density : read57 lo ≤ V N (exp j.band.Z) := by
  refine le_trans ?_ (f.ok.inner.minimal N)
  rw [f.ok.base_value]
  exact f.volume.1
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma allowed : Good w (exp j.band.Z) := by
  have h₁ := f.ok.ok.1
  have h₂ := f.ok.ok.2.1
  refine ⟨by rw [f.head];omega,?_,?_⟩
  · rw [f.head]
    exact lt_of_not_ge (fun hh => h₂.not_ge (f.ok.cut.le.mp hh))
  intro i
  obtain ⟨x,hp,hu⟩ := f.bids i
  rw [← f.ok.mask_base] at hp
  exact Centered.pays f.ok.inner hp hu (f.ok.base_value.symm ▸ f.volume.1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
lemma starting (hlow : ∃ x : Ticket, CenterPlain (mask (oddList j.k)) false x.val ∧ Lower lo hi x G R)
    (he : Even N) (hl : 21 ≤ log N) (hz : exp j.band.Z ≤ exp (log N/8)) :
    B .first N (exp j.band.Z) * ((G:ℝ)/1000000 - rho N * R) ≤ hS N (exp j.band.Z) 1 := by
  obtain ⟨x,hp,hu⟩ := hlow
  rw [← f.ok.mask_base] at hp
  refine Centered.gross f.ok.inner hp hu ?_ ?_ he hl hz
  · rw [f.ok.base_value]; exact f.volume.1
  rw [f.ok.base_value]; exact f.volume.2
end Schedules
end BlockData
end Second.Frames.Window.Deep
end
end

/- LoghatMidMath -/
section
noncomputable section
namespace Second.Frames.Window.Deep
open Real Finset
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g g_pos)
open Second.Early ShortBesselRow
open scoped Classical
variable {N q l d : ℕ} {s : Finset ℕ} {P D I J : List ℕ} {c : Board} {r : ShortBesselRow}
open ChenLoghat.Dyn (read57 Ticket atomBand_iff atomBand_nodup v_atomBand mask atomBand)
open SpectralChen.Resolvent.Finite (log_bound)
open ChenLoghat (rho hS inactiveMark)
open ChenLoghat.Blend (flow1 shortPrimes charge ramp)
open ChenLoghat.WindowWide (kernel)
open SignedReflection.Targets (GRH)
open Bounds (Band)
namespace BlockData
variable {j : BlockData} {d n : ℕ} {a : Cell}
open ChenLoghat.Wide.Allowance (SpanBill)
open ChenLoghat.Wide.Allowance.SquareSum (RangeBill)
open ChenLoghat.Blend (debit debit_bound ramp_gate)
open ChenLoghat.Rough (Amount)
open SpectralChen.Resolvent.Finite (prec lower)
namespace Costs
variable {u : Costs} {code : ℕ}
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem center_square (h : j.Ready) (f : Schedules j u.menu u.lo u.hi)
    (hc : u.audit)
    (hr : RangeBill (4*j.x.z) u.endpoint u.sum)
    (hl : 46 ≤ log N) (hz : exp j.band.Z ≤ exp (log N/8)) (y : ℝ) :
    (∑ p ∈ (SpectralChen.Intervals.Rows.band N (exp j.band.Z) y).filter (fun q => q < u.Q),
      hS N (exp j.band.Z) (sq p)) ≤
      ChenLoghat.Wide.Allowance.bill N (exp j.band.Z) u.ia u.id' := by
  refine ChenLoghat.Wide.Allowance.SquareSum.small (f.allowed.pays u.index)
    hc.2.2.2 hl hz (by linarith only [h.minimum]) ?_ hc.2.2.1 hr y
  apply exp_le_exp.mpr
  change _ ≤ (j.x.z:ℝ)/16
  push_cast
  exact le_of_eq (by ring)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem spill (x : j.band.Step N d) (f : Schedules j u.menu u.lo u.hi)
    (hc : u.audit) (hl : 46 ≤ log N) (hL : log N ≤ u.bound)
    (ht : 5/16 * (ChenLoghat.Rough.beyondU u.bound).tailU u.Q ≤
      read57 u.lo * ((u.τ:ℝ)/1000000)) :
    Amount N u.Q (exp j.band.Z) (exp (x.pane.Y-x.pane.h)) ≤
      ((u.τ:ℝ)/1000000) * B .first N (exp j.band.Z) := by
  have hw : (u.Q:ℝ) ≤ 1000000 := by exact_mod_cast hc.2.1
  have hx : exp (38/16) < 11 := ChenLoghat.cut_size.2
  refine ChenLoghat.Rough.beyond_squares hc.1 f.ok.inner hl hL
    (by linarith only [hx,f.ok.minimum]) (by linarith only [hw,f.ok.width x]) ?_
  rw [f.ok.base_value]
  exact ht.trans (mul_le_mul_of_nonneg_right f.volume.1 (by positivity))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem centered (x : j.band.Step N d) (g : GRH) (f : Schedules j u.menu u.lo u.hi)
    (hc : u.audit) (hr : RangeBill (4*j.x.z) u.endpoint u.sum)
    (hf : SpanBill u.menu (4*j.x.z) (j.x.u+j.x.h) j.x.h code u.aq u.dq)
    (hl : 46 ≤ log N) (hL : log N ≤ u.bound)
    (hz : exp j.band.Z ≤ exp (log N/8)) (hu : x.pane.Y ≤ log N/2)
    (ht : 5/16 * (ChenLoghat.Rough.beyondU u.bound).tailU u.Q ≤
      read57 u.lo * ((u.τ:ℝ)/1000000)) :
    ChenLoghat.Blend.debit N (exp j.band.Z) (ramp x.pane) +
      B .first N (exp j.band.Z) * inactiveMark N j.band.outside.toFinset/2 ≤
      B .first N (exp j.band.Z) * (u.base + rho N * u.rate) := by
  let Z := exp j.band.Z
  let y := exp (x.pane.Y - x.pane.h)
  let S := SpectralChen.Intervals.Rows.band N Z y
  have hn : 4 ≤ N := le_trans (by decide) x.size
  have h₀ := debit_bound (ramp_gate x.pane (by rw [x.low]; positivity)) (f.ok.cutoff x).2.1 N
  have hmark := f.ok.marks x
  have hh : exp (((4*j.x.z:ℕ):ℝ)/64) ≤ Z := by
    apply exp_le_exp.mpr
    change _ ≤ (j.x.z:ℝ)/16
    push_cast
    exact le_of_eq (by ring)
  have h₁ := hf.full g f.allowed hn (by linarith only [hl]) (by linarith only [f.ok.minimum])
    hz x.pane rfl rfl hu _ hh hmark.1 hmark.2
  have h₂ := center_square f.ok f hc hr hl hz y
  have h₃ := spill x f hc hl hL ht
  change (∑ q ∈ S.filter (fun q => u.Q ≤ q), hS N Z (sq q))/2 +
      (∑ q ∈ outer N y,hS N Z (sq q)) ≤ ((u.τ:ℝ)/1000000)*B .first N Z at h₃
  have h₄ := sum_filter_add_sum_filter_not S (fun q => q < u.Q) (fun q => hS N Z (sq q))
  simp only [not_lt] at h₄
  unfold ChenLoghat.Wide.Allowance.bill at h₁ h₂
  unfold base rate
  linarith only [h₀,h₁,h₂,h₃,h₄]
end Costs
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
open ChenLoghat.Dyn (CenterPlain oddList Lower)
open ChenLoghat.Blend (variable_net ramp_gate)
open ChenLoghat.Wide.Allowance (SpanBill)
open ChenLoghat.Wide.Allowance.SquareSum (RangeBill)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
structure Solution (j : BlockData) (u : Costs) : Prop where
  reg : j.band.Regular
  tr : j.Tracked
  f : Schedules j u.menu u.lo u.hi
  out : ∃ x : Ticket, CenterPlain (mask (oddList j.k)) false x.val ∧
    Lower u.lo u.hi x u.gross u.pay
  audit : u.audit
  bill : RangeBill (4*j.x.z) u.endpoint u.sum
  span : ∃ code : ℕ, SpanBill u.menu (4*j.x.z) (j.x.u+j.x.h) j.x.h code u.aq u.dq
  check : u.check j = true
  tail : 5/16 * (ChenLoghat.Rough.beyondU u.bound).tailU u.Q ≤
    read57 u.lo * ((u.τ:ℝ)/1000000)
  ends : (j.x.hi:ℝ)/64 - 0.287 - 2*((j.x.u:ℝ)/64) ≤ j.band.stop
  cover : u.rate + u.pay ≤ u.reserve
  funds : (u.cash:ℝ)/100000000000 + u.base + u.margin ≤ u.start
  denom : 0 < u.target
namespace Solution
variable {u : Costs} (p : Solution j u)
include p
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem effective (g : GRH) (x : j.band.Step N d) (he : Even N)
    (hl : 46 ≤ log N) (hu : log N ≤ u.bound)
    (hz : j.band.Z ≤ log N/8) (hy : j.band.y ≤ log N/2)
    (hmax : (log N - 0.836) * 0.6964 ≤ u.weight*log N)
    (hmin : 6*u.weight < u.target*log N*(u.margin*read57 u.lo)) :
    (N:ℝ)/(u.target*log N^2) < (ChenMiddle.count N:ℝ) := by
  have hn : 4 ≤ N := le_trans (by decide) x.size
  obtain ⟨code,hcode⟩ := p.span
  have hg := p.f.starting p.out he (by linarith only [hl]) (exp_le_exp.mpr hz)
  have ho := Costs.centered x g p.f p.audit p.bill hcode hl hu (exp_le_exp.mpr hz) hy p.tail
  have hr := p.tr.direct x g (Costs.under x p.check) p.ends
  have gate := ramp_gate x.pane (by rw [x.low];positivity)
  refine variable_net (δ:=u.margin) (κ:=u.weight) (Nat.cast_pos.mpr p.denom) gate
    (by omega) (by linarith only [hl]) (by unfold Costs.weight; positivity)
    hmax (p.tr.ok.cutoff x) ?_ (by unfold Costs.margin;positivity) p.f.density hmin
  have hb := (B_pos hn .first (exp j.band.Z)).le
  have hρ : 0 ≤ rho N := by unfold rho; positivity
  have h₁ := mul_le_mul_of_nonneg_left (Costs.reserve_bound x p.check) hb
  have h₂ := mul_le_mul_of_nonneg_left p.funds hb
  have h₃ := mul_le_mul_of_nonneg_left p.cover (mul_nonneg hb hρ)
  unfold Costs.start at h₂
  linarith only [hg,ho,hr,h₁,h₂,h₃]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 3400000 in
theorem interval (g : GRH) (he : Even N)
    (hl : 46 ≤ log N) (hu : log N ≤ u.bound)
    (hz : j.band.Z ≤ log N/8) (hy : j.band.y ≤ log N/2)
    (hmax : (log N - 0.836) * 0.6964 ≤ u.weight*log N)
    (hmin : 6*u.weight < u.target*log N*(u.margin*read57 u.lo))
    (he₀ : j.band.x.lo ≤ j.band.x.hi)
    (h₁ : (j.band.x.lo:ℝ) ≤ 64*log N+1)
    (h₂ : 64*log N ≤ j.band.x.hi) :
    (N:ℝ)/(u.target*log N^2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Bounds.Band.choose p.reg he₀ h₁ h₂
  exact p.effective g x he hl hu hz hy hmax hmin
end Solution
end BlockData
end Second.Frames.Window.Deep
end
end
