import Conjectures.Goldbach.ZwsAllSpectral.Reflect37

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
open Finset Real SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
variable {N a q r p : ℕ}
def loss13 (N : ℕ) : ℝ := if 13 ∣ N then 11/12 else 1
theorem loss13_pos (N : ℕ) : 0 < loss13 N := by unfold loss13; split <;> norm_num
def pass13 (N a : ℕ) := Eleven.pass11 N a && decide (N % 13 ≠ a % 13)
def test13 (N a : ℕ) : ℝ := if pass13 N a then 1 else 0
lemma prime13 (hp : p.Prime) (hb : 180 ≤ bin p) : 13 < p := by
  by_contra! hn
  have hh := (bin_log hp).1
  have h₁ := log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ))
    (by exact_mod_cast hn : (p:ℝ) ≤ 13)
  have h₂ : log 13 ≤ 2.8125 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.8125) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith [show (180:ℝ) ≤ bin p by exact_mod_cast hb]
lemma one_missing : ∀ v a : Fin 13, v.val ≠ 0 → a.val ≠ 0 →
    ∃ u : Fin 12, v.val = (a.val * (u.val+1))  %  13 := by decide +kernel
lemma eleven_present : ∀ a : Fin 13, 11 ≤ vec 1
    (fun u => if a.val ≠ u+1 then 1 else 0) 12 := by decide +kernel
set_option maxHeartbeats 1800000 in
lemma loss13_bound (ha : ¬13 ∣ a)
    (s : Finset ℕ) (hs : ∀ p ∈ s, N % 13 ≠ (a*p) % 13)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) {U : ℝ}
    (hu : ∀ u < 12, ∑ p ∈ s.filter (fun p => p % 13 ≠ u+1), f p ≤ U) :
    loss13 N * (∑ p ∈ s, f p) ≤ U := by
  by_cases h : 13 ∣ N
  · have hh := sum_le_sum (s:=range 12) (fun u hu' => hu u (mem_range.mp hu'))
    simp only [sum_filter,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at hh
    rw [sum_comm] at hh
    have he : 11 * (∑ p ∈ s, f p) ≤ 12*U := by
      refine le_trans ?_ hh
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      have ht := eleven_present ⟨p % 13,Nat.mod_lt _ (by decide)⟩
      rw [vec_one] at ht
      have hh' := (Nat.cast_le (α:=ℝ)).mpr ht
      simp only [Nat.cast_ofNat,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] at hh'
      have hh'' := mul_le_mul_of_nonneg_right hh' (hf p)
      simpa only [sum_mul,ite_mul,one_mul,zero_mul] using hh''
    rw [loss13,ite_eq_left h]
    linarith only [he]
  obtain ⟨u,he⟩ := one_missing ⟨N % 13,Nat.mod_lt _ (by decide)⟩
    ⟨a % 13,Nat.mod_lt _ (by decide)⟩ (fun h' => h (Nat.dvd_of_mod_eq_zero h'))
    (fun h' => ha (Nat.dvd_of_mod_eq_zero h'))
  have ht : s.filter (fun p => p % 13 ≠ u.val+1) = s := by
    refine filter_true_of_mem fun p hp he' => hs p hp ?_
    rw [Nat.mul_mod a p,he']
    exact he
  rw [loss13,ite_eq_right h,one_mul,←ht]
  exact hu _ u.isLt
def loss (N : ℕ) : ℝ := Eleven.loss N * loss13 N
theorem loss_pos (N : ℕ) : 0 < loss N := mul_pos (Eleven.loss_pos _) (loss13_pos _)
set_option maxHeartbeats 1800000 in
lemma loss_bound (ha : ¬11 ∣ a) (hb : ¬13 ∣ a)
    (s : Finset ℕ) (hs : ∀ p ∈ s, N % 11 ≠ (a*p) % 11 ∧ N % 13 ≠ (a*p) % 13)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) {U : ℝ}
    (hu : ∀ u < 120, ∑ p ∈ s.filter (fun p => ¬banned u p), f p ≤ U) :
    loss N * (∑ p ∈ s, f p) ≤ U := by
  rw [loss,mul_assoc,mul_sum]
  refine Eleven.loss_bound ha s (fun p hp => (hs p hp).1) (fun p => loss13 N * f p)
    (fun p => mul_nonneg (loss13_pos N).le (hf p)) ?_
  intro u hu'
  rw [←mul_sum]
  refine loss13_bound hb _ (fun p hp => (hs p (mem_filter.mp hp).1).2) f hf ?_
  intro v hv
  rw [filter_filter]
  have he : s.filter (fun p => p % 11 ≠ u+1 ∧ p % 13 ≠ v+1) =
      s.filter (fun p => ¬banned (u+10*v) p) := by
    ext p
    have h₁ : (u+10*v) % 10=u := by omega
    have h₂ : (u+10*v)/10=v := by omega
    simp only [mem_filter,banned,h₁,h₂,not_or,ne_eq]
  rw [he]
  exact hu _ (by omega)
theorem target13 (c : Cell) (N : ℕ) : c.Target N 13 (test13 N) := by
  intro p hp h hpos
  have hn := (mem_rows.mp hp).1
  have h₁ : 13 < p := by exact_mod_cast h
  have ht : Eleven.pass11 N (N-p) = true := by
    have he := Eleven.target11 c N p hp (by linarith : (11:ℝ) < p) hpos
    by_contra hf
    simp [Eleven.test11,hf] at he
  have hv : N % 13 ≠ (N-p) % 13 := by
    intro he
    have hd := (Nat.modEq_iff_dvd' (Nat.sub_le N p)).mp (show N-p ≡ N [MOD 13] from he.symm)
    rw [Nat.sub_sub_self hn.le] at hd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) (mem_rows.mp hp).2.1).mp hd
    omega
  simp [test13,pass13,ht,hv]
theorem thirteenTest (c : Cell) {C : ℕ} (hC : 22 ≤ C) (hn : 52 ≤ N) (hu : c.b ≤ C) (hl : log N ≤ c.b) :
    Cell.hTripleWeight N c.z c.y ≤ c.qL C N (test13 N) := by
  have hF : ∀ u, 0 ≤ test13 N u := fun u => by unfold test13; split <;> norm_num
  refine le_trans ?_ (c.qSum_mass hC hF N)
  apply sum_le_sum
  intro t h
  by_cases hs : ChenLoghat.weight N t = 0
  · rw [hs,zero_mul,zero_div]
    exact mul_nonneg (c.qMass_nonneg hC _ _) (hF _)
  rcases Nat.eq_zero_or_pos (triples c.y (N-t)) with he|hp
  · rw [he,Nat.cast_zero,mul_zero,zero_div]
    exact mul_nonneg (c.qMass_nonneg hC _ _) (hF _)
  have ht : (13:ℝ) < t := by
    exact_mod_cast (show 13 < t by have := (ChenLoghat.weight_support hs).1; omega)
  rw [target13 c N t h ht hp,mul_one]
  exact c.qCharge_le hC (by omega) hu hl h
end SignedReflection.Reciprocal.Micro.Joint.Multi
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
open Eleven (prime11)
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {a : Grid} {z d j w v n H N q r s C : ℕ} {c : Cell}
structure Frame (a : Grid) (c : Cell) (z d C n w v H : ℕ) : Prop where
  zlow : 180 ≤ z
  short_spec : ∀ {N q : ℕ}, q ∈ c.short N → q.Prime ∧ z ≤ bin q ∧ bin q < d-2*a.y
  long_spec : ∀ {r : ℕ}, r ∈ c.long → r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top
  qhi : d ≤ 2*a.y+834
  sieve : Sieve a w n H
  lim : d-z-2*a.y+1 ≤ n
  checked : Sharp.Verified C w v
variable (h : Frame a c z d C n w v H)
include h
set_option maxHeartbeats 1800000 in
theorem Frame.pair (hh : Within N d) (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    loss N * (∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test13 N (q*r*s)) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (curve a w (turn (turn N q) (cls r)))
          (d-bin q-2*a.y-(bin r-a.y))) := by
  obtain ⟨hq,hz,-⟩ := h.short_spec hq
  obtain ⟨hr,hy,-⟩ := h.long_spec hr
  have hlo := h.sieve.sound.base.lo
  have ht := (turn_spec N q r hq (prime_seven hq (by have := h.zlow; omega))
    hr (prime_seven hr (by omega))).2
  obtain ⟨e,he,he'⟩ := shift hh hq hr
  let k := d-bin q-2*a.y-(bin r-a.y)
  let t := turn N (q*r)
  let A := c.long.filter (fun s => pass13 N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ a.y ≤ bin s ∧ bin s < a.top ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb'⟩ := h.long_spec hs
    simp only [pass13,Eleven.pass11,Bool.and_eq_true] at hs'
    exact ⟨hp,hb,hb',ht s hs'.1.1⟩
  have hk : k < a.width := by have := h.sieve.len; have := h.lim; unfold k; omega
  have hmod : ¬11 ∣ q*r := by
    rw [(by decide : Nat.Prime 11).dvd_mul,not_or]
    refine ⟨fun hq' => ?_,fun hr' => ?_⟩
    · have hle := prime11 hq (by have := h.zlow; omega)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hq).mp hq'
      omega
    have hle := prime11 hr (by omega)
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hr).mp hr'
    omega
  have hmod' : ¬13 ∣ q*r := by
    rw [(by decide : Nat.Prime 13).dvd_mul,not_or]
    refine ⟨fun hq' => ?_,fun hr' => ?_⟩
    · have hle := prime13 hq (h.zlow.trans hz)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hq).mp hq'
      omega
    have hle := prime13 hr (by omega)
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hr).mp hr'
    omega
  have hm : loss N * (∑ s ∈ A, 1/(s:ℝ) * (W w (k-e-(bin s-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (curve a w t) k := by
    refine loss_bound hmod hmod' A (fun _ hs => ?_) _ (by intro; positivity) ?_
    · have he' := (mem_filter.mp hs).2
      simp only [pass13,Eleven.pass11,Bool.and_eq_true,decide_eq_true_eq] at he'
      exact ⟨he'.1.2,he'.2⟩
    intro u hu
    refine h.sieve.inner hu hk he _ ?_
    intro s hs
    obtain ⟨hs,hv⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb',hm⟩ := ha s hs
    exact ⟨hp,hb,hb',hm,hv⟩
  rw [← turn_mul]
  have hp : ∀ s, Sharp.kernel C (arg N q r s) * test13 N (q*r*s) =
      if pass13 N (q*r*s) then Sharp.kernel C (arg N q r s) else 0 := by
    intro s
    simp only [test13,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_left_comm _ (loss N)]
  apply mul_le_mul_of_nonneg_left _ (loss_pos _).le
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := h.checked.win (by unfold arg; have := hs.pos; positivity)
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-a.y) by unfold k; omega] at hh
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
set_option maxHeartbeats 1800000 in
theorem Frame.short (hh : Within N d) (hq : q ∈ c.short N) :
    loss N * (∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test13 N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-z-2*a.y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have he : d-z-2*a.y-(bin q-z) = d-bin q-2*a.y := by omega
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have hm := h.sieve.outer (turn_lt N q) hk c.long (fun _ hr => h.long_spec hr)
  rw [turn_score N hp (prime_seven hp (by have := h.zlow; omega))] at hm
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hq hr) ?_
  rw [←mul_sum,he]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
set_option maxHeartbeats 1800000 in
theorem Frame.net (hh : Within N d) :
    loss N * (∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test13 N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * Sharp.total z (d-z-2*a.y+1) H := by
  have hz := h.zlow
  have hhi := h.qhi
  have hs : Above (c.short N) z := fun q hq => ⟨(h.short_spec hq).1,(h.short_spec hq).2.1⟩
  have ht : ∀ q ∈ c.short N, bin q-z < d-z-2*a.y+1-1 := by
    intro q hq
    obtain ⟨_,hp,hu⟩ := h.short_spec hq
    omega
  have ham := mass_fiber hs ht 1 (fun i => (atN R H (d-z-2*a.y-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hq => h.short hh hq) ?_
  rw [←mul_sum,ham,Sharp.total,vec_one,Nat.cast_sum]
  have he := E_pos
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [Nat.cast_mul,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs) (by positivity)
end SignedReflection.Reciprocal.Micro.Joint.Multi
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
open Ext (Slice Rounding bin_start)
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {a : Grid} {b : Slice} {i N r q y j n w v H : ℕ}
structure Packet (a : Grid) (b : Slice) (j n w v H : ℕ) : Prop where
  zlow : 180 ≤ 4*b.z
  start : Rounding (4*b.y) j = true
  align : a.y = 4*b.y
  lim : b.clock 15 - 4*b.z - 2*a.y + 1 ≤ n
  high : b.clock 15 ≤ a.top+4*b.z+a.y+18
  qhi : b.clock 15 ≤ 2*a.y+834
  sieve : Sieve a w n H
  checked : Sharp.Verified (b.base+1) w v
variable (h : Packet a b j n w v H)
include h
lemma Packet.short (hq : q ∈ (b.trim i).short N) :
    q.Prime ∧ 4*b.z ≤ bin q ∧ bin q < b.clock i - 2*a.y := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos ((b.trim i).b-2*(b.trim i).Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ (b.trim i).Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have he := b.clock_eq i
  dsimp [Ext.Slice.trim] at hw hx
  have hs : 4*b.z < bin q+1 := by exact_mod_cast (show 4*(b.z:ℝ) < bin q+1 by linarith)
  have ht : bin q+2*a.y < b.clock i := by
    rw [h.align]
    exact_mod_cast (show (bin q:ℝ)+2*(4*(b.y:ℝ)) < b.clock i by linarith)
  exact ⟨hp,by omega,by omega⟩
lemma Packet.long (hi : i < 16) (hr : r ∈ (b.trim i).long) :
    r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top := by
  obtain ⟨_,hp,ha,hb⟩ := mem_filter.mp hr
  have hh : b.clock i ≤ a.top+4*b.z+a.y+18 :=
    le_trans (by unfold Ext.Slice.clock; omega) h.high
  rw [h.align] at hh
  have he := (Nat.cast_le (α:=ℝ)).mpr hh
  rw [←b.clock_eq] at he
  push_cast at he
  dsimp [Cell.U,Ext.Slice.trim] at ha hb
  refine ⟨hp,?_,?_⟩
  · rw [h.align]
    apply bin_start h.start hp
    push_cast
    linarith
  · exact_mod_cast (show (bin r:ℝ) < a.top by linarith [bin_log hp])
theorem Packet.frame (hi : i < 16) :
    Frame a (b.trim i) (4*b.z) (b.clock i) (b.base+1) n w v H := by
  have hm : b.clock i ≤ b.clock 15 := by unfold Ext.Slice.clock;omega
  refine ⟨h.zlow,fun hq => h.short hq,fun hr => h.long hi hr,hm.trans h.qhi,h.sieve,?_,h.checked⟩
  have := h.lim
  omega
end SignedReflection.Reciprocal.Micro.Joint.Multi
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Quadratic.Mark (log_lower)
open Ext (Slice bill)
variable {a : Grid} {b : Slice} {N i j n w v H m A D : ℕ}
set_option maxHeartbeats 2500000 in
theorem v45 (N : ℕ) :
    0.2578125 * ((score N:ℝ)/15) ≤ loss N * V N (exp (45/16)) := by
  have hh : exp (45 / (16:ℝ)) < (17:ℕ) := by
    rw [← lt_log_iff_exp_lt (by positivity)]
    have h := log_lower (by norm_num : (0:ℝ)<17) 131
    norm_num at h ⊢
    linarith only [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Eleven.v_subset11 (N:=N) hh {3,5,7,11,13}
    (by simp) (by decide)) (loss_pos N).le)
  norm_num [prod_insert,score,loss,Eleven.loss,loss13,Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> norm_num
lemma size52 (hn : 4 ≤ N) (ha : 22 ≤ log N) : 52 ≤ N := by
  by_contra! h
  have h₁ := log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ 2^6 by exact_mod_cast (by omega : N ≤ 2^6))
  rw [log_pow] at h₁
  push_cast at h₁
  linarith only [h₁,ha,Real.log_two_lt_d9]
set_option maxHeartbeats 1800000 in
theorem clip_charge (hn : 0 < N) (hl : log N ≤ (b.cell i).b) :
    (b.cell i).qL (b.base+1) N (test13 N) ≤ (b.cell i).b / 4 *
      ∑ q ∈ (b.trim i).short N, ∑ r ∈ (b.trim i).long, ∑ s ∈ (b.trim i).long,
        Sharp.kernel (b.base+1) (arg N q r s) * test13 N (q*r*s) := by
  classical
  let K (a : Cell.Triple) := Sharp.kernel (b.base+1) ((Cell.prod a:ℝ)/N)
  let F (a : Cell.Triple) := K a * test13 N (Cell.prod a)
  let A := ((b.cell i).sample N).filter fun a => K a ≠ 0
  have hA : A ⊆ (b.trim i).sample N := by
    intro a ha
    obtain ⟨q,r,s⟩ := a
    simp only [A,Cell.sample,mem_filter,mem_product] at ha
    exact mem_product.mpr ⟨(Ext.Slice.clip_product hn hl ha.1.1 ha.1.2.1 ha.1.2.2 ha.2).1,
      mem_product.mpr (Ext.Slice.clip_product hn hl ha.1.1 ha.1.2.1 ha.1.2.2 ha.2).2⟩
  have he : ∑ a ∈ (b.cell i).sample N, F a ≤ ∑ a ∈ (b.trim i).sample N, F a := by
    rw [←sum_subset (show A ⊆ (b.cell i).sample N from filter_subset _ _)
      (show ∀ a ∈ (b.cell i).sample N, a ∉ A → F a = 0 by
        intro a ha h
        have hz : K a = 0 := by by_contra hf; exact h (mem_filter.mpr ⟨ha,hf⟩)
        exact show K a * _ = _ by rw [hz,zero_mul])]
    exact sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ =>
      mul_nonneg (Sharp.kernel_nn (by have := b.lo; omega) _) (by unfold test13;split <;> norm_num))
  have hp := (b.cell i).bpos
  simpa only [Cell.qL,Cell.qDensity,Cell.sample,sum_product,Cell.prod,K,F,arg,mul_sum,mul_assoc]
    using (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (b.cell i).b/4))
set_option maxHeartbeats 2600000 in
theorem Packet.reflection (h : Packet a b j n w v H)
    (hn : 4 ≤ N) (hi : i < 16) (hd : 0 < D) (hb : bill b i H m A D)
    (hv : ((A:ℝ)/D) * ((score N:ℝ)/15) ≤ loss N * V N (exp (b.z/16)))
    (hl : (b.base:ℝ)+(i:ℝ)/16 ≤ log N)
    (hu : log N ≤ (b.base:ℝ)+((i:ℝ)+1)/16) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (b.z/16)), ChenLoghat.weight N p * triples (exp (b.y/16)) (N-p) / 2) ≤
      ((m:ℝ)/1000000) * B .first N (exp (b.z/16)) := by
  have hh : Within N (b.clock i) := by
    constructor
    · rw [←b.clock_eq]
      dsimp [Ext.Slice.cell]
      linarith
    · rw [←b.clock_eq]
      dsimp [Ext.Slice.cell]
      linarith
    · omega
  have hc : (b.cell i).b ≤ (↑(b.base+1:ℕ):ℝ) := by
    dsimp [Ext.Slice.cell]
    push_cast
    linarith [show (i:ℝ) ≤ 15 by exact_mod_cast (by omega : i ≤ 15)]
  have hbase : (22:ℝ) ≤ b.base := by exact_mod_cast b.lo
  have hn' := size52 hn (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hf := (thirteenTest (b.cell i) (by have := b.lo; omega : 22 ≤ b.base+1) hn' hc hu).trans
    (clip_charge (b:=b) (i:=i) hh.pos hu)
  refine le_of_mul_le_mul_left ?_ (loss_pos N)
  refine le_trans (mul_le_mul_of_nonneg_left hf (loss_pos N).le) ?_
  rw [mul_left_comm (loss N) ((b.cell i).b/4)]
  have hhp := (b.cell i).bpos
  refine (mul_le_mul_of_nonneg_left ((h.frame hi).net hh) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (Ext.price hd hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left hv
    (by positivity : (0:ℝ) ≤ ((m:ℝ)/1000000)*(N:ℝ)/6)
  change _ ≤ loss N * (((m:ℝ)/1000000)*((N:ℝ)*V N (exp (b.z/16))/6))
  rw [h.align]
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Micro.Joint.Multi
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
open Eleven (prime11)
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {a : Grid} {z d j w v n H N q r s C : ℕ} {c : Cell}
lemma fine_shift (hh : Within N d) (hq : q.Prime) (hr : r.Prime) :
    ∃ e : ℕ, e ≤ 5 ∧ ∃ b : ℕ, b < 16 ∧ ∀ s : ℕ, s.Prime →
    (↑(bin q + bin r + bin s + e : ℕ):ℝ)+(b:ℝ)/16-d ≤ 64*log (arg N q r s) ∧
    64*log (arg N q r s) ≤ (↑(bin q + bin r + bin s + e : ℕ):ℝ)+1+((b:ℝ)+1)/16-d := by
  let u := (d:ℝ) - 64*log N + (64*log q - bin q) + (64*log r - bin r)
  have hu : 0 ≤ u := by unfold u; linarith [hh.high,bin_log hq,bin_log hr]
  have hu' : u ≤ 6 := by unfold u; linarith [hh.low,bin_log hq,bin_log hr]
  have hu'' : ∃ e : ℕ, e ≤ 5 ∧ (e:ℝ) ≤ u ∧ u ≤ e+1 := by
    by_cases he : 5 ≤ u
    · exact ⟨5,by decide,by simpa using he,by push_cast; linarith⟩
    exact ⟨⌊u⌋₊,(Nat.floor_lt hu).mpr (show u < (5:ℕ) by push_cast; linarith) |>.le,
      Nat.floor_le hu,(Nat.lt_floor_add_one u).le⟩
  obtain ⟨e,he,ha,hb⟩ := hu''
  have hsub : ∃ b : ℕ, b < 16 ∧ (b:ℝ) ≤ 16*(u-e) ∧ 16*(u-e) ≤ (b:ℝ)+1 := by
    by_cases h : 15 ≤ 16*(u-e)
    · exact ⟨15,by decide,by push_cast;linarith,by push_cast;linarith⟩
    have hu₀ : 0 ≤ 16*(u-e) := by linarith
    exact ⟨⌊16*(u-e)⌋₊,(Nat.floor_lt hu₀).mpr (by push_cast;linarith),
      Nat.floor_le hu₀,(Nat.lt_floor_add_one _).le⟩
  obtain ⟨b,hb₀,hb₁,hb₂⟩ := hsub
  refine ⟨e,he,b,hb₀,fun s hs => ?_⟩
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hx : log (arg N q r s) = log q + log r + log s - log N := by
    unfold arg
    rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  unfold u at hb₁ hb₂
  rw [hx]
  push_cast
  constructor <;> linarith only [hb₁,hb₂,bin_log hs]
structure Frame (a : Grid) (c : Cell) (z d C n w v H : ℕ) : Prop where
  zlow : 180 ≤ z
  short_spec : ∀ {N q : ℕ}, q ∈ c.short N → q.Prime ∧ z ≤ bin q ∧ bin q < d-2*a.y
  long_spec : ∀ {r : ℕ}, r ∈ c.long → r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top
  qhi : d ≤ 2*a.y+834
  sieve : Sieve a w n H
  lim : d-z-2*a.y+1 ≤ n
  checked : Fine.Verified C w v
variable (h : Frame a c z d C n w v H)
include h
set_option maxHeartbeats 5000000 in
theorem Frame.pair (hh : Within N d) (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    loss N * (∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test13 N (q*r*s)) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (curve a w (turn (turn N q) (cls r)))
          (d-bin q-2*a.y-(bin r-a.y))) := by
  obtain ⟨hq,hz,-⟩ := h.short_spec hq
  obtain ⟨hr,hy,-⟩ := h.long_spec hr
  have hlo := h.sieve.sound.base.lo
  have ht := (turn_spec N q r hq (prime_seven hq (by have := h.zlow; omega))
    hr (prime_seven hr (by omega))).2
  obtain ⟨e,he,b,hb₀,he'⟩ := fine_shift hh hq hr
  let k := d-bin q-2*a.y-(bin r-a.y)
  let t := turn N (q*r)
  let A := c.long.filter (fun s => pass13 N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ a.y ≤ bin s ∧ bin s < a.top ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb'⟩ := h.long_spec hs
    simp only [pass13,Eleven.pass11,Bool.and_eq_true] at hs'
    exact ⟨hp,hb,hb',ht s hs'.1.1⟩
  have hk : k < a.width := by have := h.sieve.len; have := h.lim; unfold k; omega
  have hmod : ¬11 ∣ q*r := by
    rw [(by decide : Nat.Prime 11).dvd_mul,not_or]
    refine ⟨fun hq' => ?_,fun hr' => ?_⟩
    · have hle := prime11 hq (by have := h.zlow; omega)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hq).mp hq'
      omega
    have hle := prime11 hr (by omega)
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) hr).mp hr'
    omega
  have hmod' : ¬13 ∣ q*r := by
    rw [(by decide : Nat.Prime 13).dvd_mul,not_or]
    refine ⟨fun hq' => ?_,fun hr' => ?_⟩
    · have hle := prime13 hq (h.zlow.trans hz)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hq).mp hq'
      omega
    have hle := prime13 hr (by omega)
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) hr).mp hr'
    omega
  have hm₁ (e : ℕ) (he : e ≤ 6) : loss N * (∑ s ∈ A, 1/(s:ℝ) * (W w (k-e-(bin s-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (curve a w t) k := by
    refine loss_bound hmod hmod' A (fun _ hs => ?_) _ (by intro; positivity) ?_
    · have he' := (mem_filter.mp hs).2
      simp only [pass13,Eleven.pass11,Bool.and_eq_true,decide_eq_true_eq] at he'
      exact ⟨he'.1.2,he'.2⟩
    intro u hu
    refine h.sieve.inner hu hk he _ ?_
    intro s hs
    obtain ⟨hs,hv⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb',hm⟩ := ha s hs
    exact ⟨hp,hb,hb',hm,hv⟩
  let θ : ℝ := b / 15
  have ht₀ : 0 ≤ θ := by unfold θ; positivity
  have ht₁ : 0 ≤ 1-θ := by
    unfold θ
    linarith [show (b:ℝ) ≤ 15 by exact_mod_cast (by omega : b ≤ 15)]
  have hm : loss N * (∑ s ∈ A, 1/(s:ℝ) * ((1-θ)*(W w (k-e-(bin s-a.y)):ℝ) +
      θ*(W w (k-(e+1)-(bin s-a.y)):ℝ))) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (curve a w t) k := by
    have hp := add_le_add (mul_le_mul_of_nonneg_left (hm₁ e (by omega)) ht₁)
      (mul_le_mul_of_nonneg_left (hm₁ (e+1) (by omega)) ht₀)
    simp only [mul_sum] at hp ⊢
    rw [← sum_add_distrib] at hp
    refine le_trans (le_of_eq ?_) (hp.trans_eq (by ring))
    exact sum_congr rfl fun s _ => by ring
  rw [← turn_mul]
  have hp : ∀ s, Sharp.kernel C (arg N q r s) * test13 N (q*r*s) =
      if pass13 N (q*r*s) then Sharp.kernel C (arg N q r s) else 0 := by
    intro s
    simp only [test13,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_left_comm _ (loss N)]
  apply mul_le_mul_of_nonneg_left _ (loss_pos _).le
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := h.checked.win (by unfold arg; have := hs.pos; positivity) hb₀
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-a.y) by unfold k; omega,
    show k-e-(bin s-a.y)-1 = k-(e+1)-(bin s-a.y) by omega] at hh
  unfold θ
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
set_option maxHeartbeats 1800000 in
theorem Frame.short (hh : Within N d) (hq : q ∈ c.short N) :
    loss N * (∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test13 N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-z-2*a.y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have he : d-z-2*a.y-(bin q-z) = d-bin q-2*a.y := by omega
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have hm := h.sieve.outer (turn_lt N q) hk c.long (fun _ hr => h.long_spec hr)
  rw [turn_score N hp (prime_seven hp (by have := h.zlow; omega))] at hm
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hq hr) ?_
  rw [←mul_sum,he]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
set_option maxHeartbeats 1800000 in
theorem Frame.net (hh : Within N d) :
    loss N * (∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * test13 N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * Sharp.total z (d-z-2*a.y+1) H := by
  have hz := h.zlow
  have hhi := h.qhi
  have hs : Above (c.short N) z := fun q hq => ⟨(h.short_spec hq).1,(h.short_spec hq).2.1⟩
  have ht : ∀ q ∈ c.short N, bin q-z < d-z-2*a.y+1-1 := by
    intro q hq
    obtain ⟨_,hp,hu⟩ := h.short_spec hq
    omega
  have ham := mass_fiber hs ht 1 (fun i => (atN R H (d-z-2*a.y-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hq => h.short hh hq) ?_
  rw [←mul_sum,ham,Sharp.total,vec_one,Nat.cast_sum]
  have he := E_pos
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [Nat.cast_mul,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs) (by positivity)
end SignedReflection.Reciprocal.Micro.Joint.Multi.Tight
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Finset Real SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
variable {P : List ℕ} {N : ℕ}
def passes (P : List ℕ) (N a : ℕ) := pass N a && decide (∀ d ∈ P, N % d ≠ a % d)
def tested (P : List ℕ) (N a : ℕ) : ℝ := if passes P N a then 1 else 0
theorem targetSeq (hP : Eligible P) (c : Cell) (N : ℕ) : c.Target N 31 (tested P N) := by
  intro p hp h hpos
  have hn := (mem_rows.mp hp).1
  have h₁ : 31 < p := by exact_mod_cast h
  have ht : pass N (N-p) = true := by
    have he := target c N p hp (by linarith : (7:ℝ) < p) hpos
    by_contra hf
    simp [test,hf] at he
  have hv : ∀ d ∈ P, N % d ≠ (N-p) % d := by
    intro d hd he
    have ht := (Nat.modEq_iff_dvd' (Nat.sub_le N p)).mp (show N-p ≡ N [MOD d] from he.symm)
    rw [Nat.sub_sub_self hn.le] at ht
    have := (Nat.prime_dvd_prime_iff_eq (hP.2 d hd).1 (mem_rows.mp hp).2.1).mp ht
    have := (hP.2 d hd).2.2.1
    omega
  simp only [tested,passes,ht,decide_eq_true hv,Bool.and_self,ite_true]
theorem seqTest (hP : Eligible P) (c : Cell) {C : ℕ} (hC : 22 ≤ C) (hn : 124 ≤ N) (hu : c.b ≤ C) (hl : log N ≤ c.b) :
    Cell.hTripleWeight N c.z c.y ≤ c.qL C N (tested P N) := by
  have hF : ∀ u, 0 ≤ tested P N u := fun u => by unfold tested; split <;> norm_num
  refine le_trans ?_ (c.qSum_mass hC hF N)
  apply sum_le_sum
  intro t h
  by_cases hs : ChenLoghat.weight N t = 0
  · rw [hs,zero_mul,zero_div]
    exact mul_nonneg (c.qMass_nonneg hC _ _) (hF _)
  rcases Nat.eq_zero_or_pos (triples c.y (N-t)) with he|hp
  · rw [he,Nat.cast_zero,mul_zero,zero_div]
    exact mul_nonneg (c.qMass_nonneg hC _ _) (hF _)
  have ht : (31:ℝ) < t := by
    exact_mod_cast (show 31 < t by have := (ChenLoghat.weight_support hs).1; omega)
  rw [targetSeq hP c N t h ht hp,mul_one]
  exact c.qCharge_le hC (by omega) hu hl h
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {a : Plan} {z d j w v n H N q r s C : ℕ} {c : Cell}
structure Frame (a : Plan) (c : Cell) (z d C n w v H : ℕ) : Prop where
  zlow : 188 ≤ z
  zupper : z ≤ 256
  eligible : Eligible a.prior
  valid : ∀ d ∈ a.prior, ∀ p : ℕ, p.Prime → z ≤ bin p → d < p
  short_spec : ∀ {N q : ℕ}, q ∈ c.short N → q.Prime ∧ z ≤ bin q ∧ bin q < d-2*a.y
  long_spec : ∀ {r : ℕ}, r ∈ c.long → r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top
  qhi : d ≤ 2*a.y+834
  sieve : Sieve a w n H
  lim : d-z-2*a.y+1 ≤ n
  checked : Fine.Verified C w v
variable (h : Frame a c z d C n w v H)
include h
set_option maxHeartbeats 5000000 in
theorem Frame.pair (hh : Within N d) (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    loss a.prior N * (∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (planned a w (turn (turn N q) (cls r)))
          (d-bin q-2*a.y-(bin r-a.y))) := by
  obtain ⟨hq,hz,-⟩ := h.short_spec hq
  obtain ⟨hr,hy,-⟩ := h.long_spec hr
  have hlo := h.sieve.sound.base.lo
  have ht := (turn_spec N q r hq (prime_seven hq (by have := h.zlow; omega))
    hr (prime_seven hr (by omega))).2
  obtain ⟨e,he,b,hb₀,he'⟩ := Multi.Tight.fine_shift hh hq hr
  let k := d-bin q-2*a.y-(bin r-a.y)
  let t := turn N (q*r)
  let A := c.long.filter (fun s => passes a.prior N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ a.y ≤ bin s ∧ bin s < a.top ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb'⟩ := h.long_spec hs
    simp only [passes,Bool.and_eq_true] at hs'
    exact ⟨hp,hb,hb',ht s hs'.1⟩
  have hk : k < a.width := by have := h.sieve.len; have := h.lim; unfold k; omega
  have hmod : ∀ d ∈ a.prior, ¬ d ∣ q*r := by
    intro m hm
    have hp := (h.eligible.2 m hm).1
    rw [hp.dvd_mul,not_or]
    refine ⟨fun hq' => ?_,fun hr' => ?_⟩
    · have hle := h.valid m hm q hq hz
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hq'
      omega
    have hle := h.valid m hm r hr (by have := h.zupper; omega)
    have := (Nat.prime_dvd_prime_iff_eq hp hr).mp hr'
    omega
  have hm₁ (e : ℕ) (he : e ≤ 6) : loss a.prior N * (∑ s ∈ A, 1/(s:ℝ) * (W w (k-e-(bin s-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned a w t) k := by
    refine loss_bound h.eligible hmod A (fun _ hs => ?_) _ (by intro; positivity) ?_
    · have he' := (mem_filter.mp hs).2
      simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at he'
      exact he'.2
    intro g hg
    refine h.sieve.inner hg hk he _ ?_
    intro s hs
    obtain ⟨hs,hv⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb',hm⟩ := ha s hs
    exact ⟨hp,hb,hb',hm,hv⟩
  let θ : ℝ := b / 15
  have ht₀ : 0 ≤ θ := by unfold θ; positivity
  have ht₁ : 0 ≤ 1-θ := by
    unfold θ
    linarith [show (b:ℝ) ≤ 15 by exact_mod_cast (by omega : b ≤ 15)]
  have hm : loss a.prior N * (∑ s ∈ A, 1/(s:ℝ) * ((1-θ)*(W w (k-e-(bin s-a.y)):ℝ) +
      θ*(W w (k-(e+1)-(bin s-a.y)):ℝ))) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned a w t) k := by
    have hp := add_le_add (mul_le_mul_of_nonneg_left (hm₁ e (by omega)) ht₁)
      (mul_le_mul_of_nonneg_left (hm₁ (e+1) (by omega)) ht₀)
    simp only [mul_sum] at hp ⊢
    rw [← sum_add_distrib] at hp
    refine le_trans (le_of_eq ?_) (hp.trans_eq (by ring))
    exact sum_congr rfl fun s _ => by ring
  rw [← turn_mul]
  have hp : ∀ s, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s) =
      if passes a.prior N (q*r*s) then Sharp.kernel C (arg N q r s) else 0 := by
    intro s
    simp only [tested,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_left_comm _ (loss a.prior N)]
  apply mul_le_mul_of_nonneg_left _ (loss_pos _ _).le
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := h.checked.win (by unfold arg; have := hs.pos; positivity) hb₀
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-a.y) by unfold k; omega,
    show k-e-(bin s-a.y)-1 = k-(e+1)-(bin s-a.y) by omega] at hh
  unfold θ
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
set_option maxHeartbeats 1800000 in
theorem Frame.short (hh : Within N d) (hq : q ∈ c.short N) :
    loss a.prior N * (∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-z-2*a.y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have he : d-z-2*a.y-(bin q-z) = d-bin q-2*a.y := by omega
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have hm := h.sieve.outer (turn_lt N q) hk c.long (fun _ hr => h.long_spec hr)
  rw [turn_score N hp (prime_seven hp (by have := h.zlow; omega))] at hm
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hq hr) ?_
  rw [←mul_sum,he]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
set_option maxHeartbeats 1800000 in
theorem Frame.net (hh : Within N d) :
    loss a.prior N * (∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * Sharp.total z (d-z-2*a.y+1) H := by
  have hz := h.zlow
  have hhi := h.qhi
  have hs : Above (c.short N) z := fun q hq => ⟨(h.short_spec hq).1,(h.short_spec hq).2.1⟩
  have ht : ∀ q ∈ c.short N, bin q-z < d-z-2*a.y+1-1 := by
    intro q hq
    obtain ⟨_,hp,hu⟩ := h.short_spec hq
    omega
  have ham := mass_fiber hs ht 1 (fun i => (atN R H (d-z-2*a.y-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hq => h.short hh hq) ?_
  rw [←mul_sum,ham,Sharp.total,vec_one,Nat.cast_sum]
  have he := E_pos
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [Nat.cast_mul,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs) (by positivity)
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Ext (Slice Rounding bin_start bill)
open SpectralChen.Intervals.Rows
open Real Finset SpectralChen.Intervals.Rows.Ordered
variable {a : Plan} {b : Slice} {i N r q y j n w v H : ℕ}
lemma size124 (hn : 4 ≤ N) (ha : 22 ≤ log N) : 124 ≤ N := by
  by_contra! h
  have h₁ := log_le_log (by positivity : (0:ℝ) < N)
    (show (N:ℝ) ≤ 2^7 by exact_mod_cast (by omega : N ≤ 2^7))
  rw [log_pow] at h₁
  push_cast at h₁
  linarith only [h₁,ha,Real.log_two_lt_d9]
set_option maxHeartbeats 1800000 in
theorem clip_charge (P : List ℕ) (hn : 0 < N) (hl : log N ≤ (b.cell i).b) :
    (b.cell i).qL (b.base+1) N (tested P N) ≤ (b.cell i).b / 4 *
      ∑ q ∈ (b.trim i).short N, ∑ r ∈ (b.trim i).long, ∑ s ∈ (b.trim i).long,
        Sharp.kernel (b.base+1) (arg N q r s) * tested P N (q*r*s) := by
  classical
  let K (a : Cell.Triple) := Sharp.kernel (b.base+1) ((Cell.prod a:ℝ)/N)
  let F (a : Cell.Triple) := K a * tested P N (Cell.prod a)
  let A := ((b.cell i).sample N).filter fun a => K a ≠ 0
  have hA : A ⊆ (b.trim i).sample N := by
    intro a ha
    obtain ⟨q,r,s⟩ := a
    simp only [A,Cell.sample,mem_filter,mem_product] at ha
    exact mem_product.mpr ⟨(Ext.Slice.clip_product hn hl ha.1.1 ha.1.2.1 ha.1.2.2 ha.2).1,
      mem_product.mpr (Ext.Slice.clip_product hn hl ha.1.1 ha.1.2.1 ha.1.2.2 ha.2).2⟩
  have he : ∑ a ∈ (b.cell i).sample N, F a ≤ ∑ a ∈ (b.trim i).sample N, F a := by
    rw [←sum_subset (show A ⊆ (b.cell i).sample N from filter_subset _ _)
      (show ∀ a ∈ (b.cell i).sample N, a ∉ A → F a = 0 by
        intro a ha h
        have hz : K a = 0 := by by_contra hf; exact h (mem_filter.mpr ⟨ha,hf⟩)
        exact show K a * _ = _ by rw [hz,zero_mul])]
    exact sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ =>
      mul_nonneg (Sharp.kernel_nn (by have := b.lo; omega) _) (by unfold tested;split <;> norm_num))
  have hp := (b.cell i).bpos
  simpa only [Cell.qL,Cell.qDensity,Cell.sample,sum_product,Cell.prod,K,F,arg,mul_sum,mul_assoc]
    using (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (b.cell i).b/4))
structure Packet (a : Plan) (b : Slice) (j n w v H : ℕ) : Prop where
  zlow : 188 ≤ 4*b.z
  zupper : 4*b.z ≤ 256
  eligible : Eligible a.prior
  valid : ∀ d ∈ a.prior, ∀ p : ℕ, p.Prime → 4*b.z ≤ bin p → d < p
  start : Rounding (4*b.y) j = true
  align : a.y = 4*b.y
  lim : b.clock 15 - 4*b.z - 2*a.y + 1 ≤ n
  high : b.clock 15 ≤ a.top+4*b.z+a.y+18
  qhi : b.clock 15 ≤ 2*a.y+834
  sieve : Sieve a w n H
  checked : Fine.Verified (b.base+1) w v
variable (h : Packet a b j n w v H)
include h
lemma Packet.short (hq : q ∈ (b.trim i).short N) :
    q.Prime ∧ 4*b.z ≤ bin q ∧ bin q < b.clock i - 2*a.y := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos ((b.trim i).b-2*(b.trim i).Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ (b.trim i).Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have he := b.clock_eq i
  dsimp [Ext.Slice.trim] at hw hx
  have hs : 4*b.z < bin q+1 := by exact_mod_cast (show 4*(b.z:ℝ) < bin q+1 by linarith)
  have ht : bin q+2*a.y < b.clock i := by
    rw [h.align]
    exact_mod_cast (show (bin q:ℝ)+2*(4*(b.y:ℝ)) < b.clock i by linarith)
  exact ⟨hp,by omega,by omega⟩
lemma Packet.long (hi : i < 16) (hr : r ∈ (b.trim i).long) :
    r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top := by
  obtain ⟨_,hp,ha,hb⟩ := mem_filter.mp hr
  have hh : b.clock i ≤ a.top+4*b.z+a.y+18 :=
    le_trans (by unfold Ext.Slice.clock; omega) h.high
  rw [h.align] at hh
  have he := (Nat.cast_le (α:=ℝ)).mpr hh
  rw [←b.clock_eq] at he
  push_cast at he
  dsimp [Cell.U,Ext.Slice.trim] at ha hb
  refine ⟨hp,?_,?_⟩
  · rw [h.align]
    apply bin_start h.start hp
    push_cast
    linarith
  · exact_mod_cast (show (bin r:ℝ) < a.top by linarith [bin_log hp])
theorem Packet.frame (hi : i < 16) :
    Frame a (b.trim i) (4*b.z) (b.clock i) (b.base+1) n w v H := by
  have hm : b.clock i ≤ b.clock 15 := by unfold Ext.Slice.clock;omega
  refine ⟨h.zlow,h.zupper,h.eligible,h.valid,fun hq => h.short hq,fun hr => h.long hi hr,hm.trans h.qhi,h.sieve,?_,h.checked⟩
  have := h.lim
  omega
omit h in
set_option maxHeartbeats 2600000 in
theorem Packet.reflection {m A D : ℕ} (hhp' : Packet a b j n w v H)
    (hn : 4 ≤ N) (hi : i < 16) (hd : 0 < D) (hb : bill b i H m A D)
    (hv : ((A:ℝ)/D) * ((score N:ℝ)/15) ≤ loss a.prior N * V N (exp (b.z/16)))
    (hl : (b.base:ℝ)+(i:ℝ)/16 ≤ log N)
    (hu : log N ≤ (b.base:ℝ)+((i:ℝ)+1)/16) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (b.z/16)), ChenLoghat.weight N p * triples (exp (b.y/16)) (N-p) / 2) ≤
      ((m:ℝ)/1000000) * B .first N (exp (b.z/16)) := by
  have hh : Within N (b.clock i) := by
    constructor
    · rw [←b.clock_eq]
      dsimp [Ext.Slice.cell]
      linarith
    · rw [←b.clock_eq]
      dsimp [Ext.Slice.cell]
      linarith
    · omega
  have hc : (b.cell i).b ≤ (↑(b.base+1:ℕ):ℝ) := by
    dsimp [Ext.Slice.cell]
    push_cast
    linarith [show (i:ℝ) ≤ 15 by exact_mod_cast (by omega : i ≤ 15)]
  have hbase : (22:ℝ) ≤ b.base := by exact_mod_cast b.lo
  have hn' := size124 hn (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hf := (seqTest hhp'.eligible (b.cell i) (by have := b.lo; omega : 22 ≤ b.base+1) hn' hc hu).trans
    (clip_charge (b:=b) (i:=i) a.prior hh.pos hu)
  refine le_of_mul_le_mul_left ?_ (loss_pos a.prior N)
  refine le_trans (mul_le_mul_of_nonneg_left hf (loss_pos a.prior N).le) ?_
  rw [mul_left_comm (loss a.prior N) ((b.cell i).b/4)]
  have hhp := (b.cell i).bpos
  refine (mul_le_mul_of_nonneg_left ((hhp'.frame hi).net hh) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (Ext.price hd hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left hv
    (by positivity : (0:ℝ) ≤ ((m:ℝ)/1000000)*(N:ℝ)/6)
  change _ ≤ loss a.prior N * (((m:ℝ)/1000000)*((N:ℝ)*V N (exp (b.z/16))/6))
  rw [hhp'.align]
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Finset
open Real SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Quadratic.Mark (log_lower)
lemma cancel {d : ℕ} {P : List ℕ} {N : ℕ} {s : Finset ℕ} (hd : 3 ≤ d) (h : d ∉ s) :
    loss (d::P) N * (∏ p ∈ insert d s, if ¬ p ∣ N then (1 - 1/((p:ℝ)-1)) else 1) =
      (loss P N * (∏ p ∈ s, if ¬ p ∣ N then (1 - 1/((p:ℝ)-1)) else 1)) * (1-1/((d:ℝ)-1)) := by
  have hx : factor d N * (if ¬ d ∣ N then (1 - 1/((d:ℝ)-1)) else 1) = 1 - 1/((d:ℝ)-1) := by
    by_cases h' : d ∣ N
    · rw [factor,ite_eq_left ⟨hd,h'⟩,ite_eq_right (not_not.mpr h'),mul_one]
      rw [Nat.cast_sub (by omega : 2 ≤ d),Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast
      have ht : (3:ℝ) ≤ d := by exact_mod_cast hd
      have he : (d:ℝ)-1 ≠ 0 := by linarith
      field_simp
      ring
    rw [factor,ite_eq_right (by tauto : ¬(3 ≤ d ∧ d ∣ N)),one_mul,ite_eq_left h']
  rw [loss,prod_insert h,mul_assoc (loss P N),←mul_assoc (factor d N),hx]
  ring
set_option maxHeartbeats 2800000 in
theorem v50 (N : ℕ) :
    (935/4096:ℝ) * ((score N:ℝ)/15) ≤ loss [19,17,13,11] N * V N (exp (50/16)) := by
  have hh : exp (50 / (16:ℝ)) < (23:ℕ) := by
    rw [← lt_log_iff_exp_lt (by positivity)]
    have h := log_lower (by norm_num : (0:ℝ)<23) 145
    norm_num at h ⊢
    linarith only [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Eleven.v_subset11 (N:=N) hh {19,17,13,11,3,5,7}
    (by simp) (by decide)) (loss_pos _ N).le)
  rw [cancel (by decide) (by decide), cancel (by decide) (by decide),
      cancel (by decide) (by decide), cancel (by decide) (by decide)]
  norm_num [prod_insert,score,loss,Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> norm_num
theorem limit50 (d : ℕ) (hd : d ∈ [19,17,13,11]) (p : ℕ) (hp : p.Prime)
    (hb : 200 ≤ bin p) : d < p := by
  have hd' : d ≤ 19 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    omega
  by_contra! hn
  have hh := (bin_log hp).1
  have h₁ := log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ))
    (by exact_mod_cast hn.trans hd' : (p:ℝ) ≤ 19)
  have h₂ : log 19 ≤ 3.125 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3.125) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith [show (200:ℝ) ≤ bin p by exact_mod_cast hb]
theorem enabled50 : Eligible [19,17,13,11] := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
open Finset
open Real SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Intervals.Rows.Quadratic.Mark (log_lower)
set_option maxHeartbeats 2800000 in
theorem v52 (N : ℕ) :
    (1785/8192:ℝ) * ((score N:ℝ)/15) ≤ loss [23,19,17,13,11] N * V N (exp (52/16)) := by
  have hh : exp (52 / (16:ℝ)) < (29:ℕ) := by
    rw [← lt_log_iff_exp_lt (by positivity)]
    have h := log_lower (by norm_num : (0:ℝ)<29) 155
    norm_num at h ⊢
    linarith only [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Eleven.v_subset11 (N:=N) hh {23,19,17,13,11,3,5,7}
    (by simp) (by decide)) (loss_pos _ N).le)
  rw [cancel (by decide) (by decide), cancel (by decide) (by decide), cancel (by decide) (by decide),
      cancel (by decide) (by decide), cancel (by decide) (by decide)]
  norm_num [prod_insert,score,loss,Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> norm_num
theorem limit52 (d : ℕ) (hd : d ∈ [23,19,17,13,11]) (p : ℕ) (hp : p.Prime)
    (hb : 208 ≤ bin p) : d < p := by
  have hd' : d ≤ 23 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    omega
  by_contra! hn
  have hh := (bin_log hp).1
  have h₁ := log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ))
    (by exact_mod_cast hn.trans hd' : (p:ℝ) ≤ 23)
  have h₂ : log 23 ≤ 3.25 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3.25) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith [show (208:ℝ) ≤ bin p by exact_mod_cast hb]
theorem enabled52 : Eligible [23,19,17,13,11] := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {K a b k : ℕ} {s : Finset ℕ}
set_option maxHeartbeats 1800000 in
theorem range_bound (G : GRH) (hs : Above s K) (hK : 960 ≤ K) (h : a ≤ b) :
    (∑ i ∈ Ico a b, mass s K i) ≤ (∑ i ∈ Ico a b, (price (K+i):ℝ)) + 7400000 := by
  have hl : (960:ℝ) ≤ K := by exact_mod_cast hK
  have hb : (a:ℝ) ≤ b := by exact_mod_cast h
  have hu : 15 ≤ ((K:ℝ)+a)/64 := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have hv : ((K:ℝ)+a)/64 ≤ ((K:ℝ)+b)/64 := by linarith
  rw [mass_range hs]
  have hh := SignedReflection.Reciprocal.S09.t2_15 G hu hv
    (s.filter (fun p => bin p-K ∈ Ico a b)) (by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_Ico.mp he
      obtain ⟨hp,hy⟩ := hs p hp
      have h₁ : (K:ℝ)+a ≤ bin p := by exact_mod_cast (by omega : K+a ≤ bin p)
      have h₂ : (bin p:ℝ)+1 ≤ K+(b:ℝ) := by exact_mod_cast (by omega : bin p+1 ≤ K+b)
      exact ⟨hp,(exp_le_exp.mpr (by linarith)).trans (bin_exp hp).1.le,
        (bin_exp hp).2.trans (exp_le_exp.mpr (by linarith))⟩)
  apply (mul_le_mul_of_nonneg_right hh E_pos.le).trans
  have hu' : ((K:ℝ)+a)/64 ≠ 0 := by linarith
  have hv' : ((K:ℝ)+b)/64 ≠ 0 := by linarith
  rw [Real.log_div hv' hu',add_mul]
  exact add_le_add (price_sum (by omega : 0 < K+a) h) (by norm_num [E])
def tailPrice (K : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  vec 1 (fun i => price (K+i) * f (k-i)) k + 7400000 * upcost f k
set_option maxHeartbeats 1800000 in
theorem weighted (G : GRH) (hs : Above s K) (hK : 960 ≤ K)
    (f : ℕ → ℕ) (fz : f 0 = 0) (k : ℕ) :
    (∑ p ∈ s, (E:ℝ)/p * f (k-(bin p-K))) ≤ (tailPrice K f k:ℝ) := by
  let t := s.filter fun p => bin p-K < k
  have ht : Above t K := fun p hp => hs p (mem_filter.mp hp).1
  have hz : ∑ p ∈ s, (E:ℝ)/p * f (k-(bin p-K)) =
      ∑ p ∈ t, (E:ℝ)/p * f (k-(bin p-K)) := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro p hp hno
    have h : k ≤ bin p-K := le_of_not_gt fun h => hno (mem_filter.mpr ⟨hp,h⟩)
    rw [Nat.sub_eq_zero_of_le h,fz,Nat.cast_zero,mul_zero]
  have hf := mass_fiber (n:=k) ht (fun _ hp => (mem_filter.mp hp).2) 1
    (fun i => (f (k-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at hf
  have hh := variation_bound (n:=k) (J:=0) (d:=fun i => mass t K i - (price (K+i):ℝ))
    f fz (show (0:ℝ) ≤ 7400000 by norm_num) (by
      intro a b hab _
      rw [sum_sub_distrib]
      split
      · have h : a = b := by omega
        simp [h]
      · exact sub_le_iff_le_add'.mpr (range_bound G ht hK hab)) (le_refl k)
  rw [hz,hf,tailPrice,vec_one,Nat.cast_add,Nat.cast_sum]
  simp only [sub_mul,sum_sub_distrib,Nat.sub_zero] at hh
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hh]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {a : Plan} {z d w v n H N q r s C u : ℕ} {c : Cell}
def low (a : Plan) (c : Cell) := c.long.filter fun p => bin p < a.top
def high (a : Plan) (c : Cell) := c.long.filter fun p => ¬bin p < a.top
lemma sum_split (a : Plan) (c : Cell) (f : ℕ → ℝ) :
    (∑ r ∈ c.long, f r) = ∑ r ∈ low a c, f r + ∑ r ∈ high a c, f r := by
  exact (sum_filter_add_sum_filter_not c.long (fun p => bin p < a.top) f).symm
theorem sym_split (a : Plan) (c : Cell) (f : ℕ → ℕ → ℝ)
    (hs : ∀ r s, f r s = f s r)
    (hz : ∀ r ∈ high a c, ∀ s ∈ high a c, f r s = 0) :
    (∑ r ∈ c.long, ∑ s ∈ c.long, f r s) =
      (∑ r ∈ low a c, ∑ s ∈ low a c, f r s) +
        2*(∑ r ∈ high a c, ∑ s ∈ low a c, f r s) := by
  have he : (∑ r ∈ low a c, ∑ s ∈ high a c, f r s) =
      ∑ r ∈ high a c, ∑ s ∈ low a c, f r s := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hs _ _
  have he' : (∑ r ∈ high a c, ∑ s ∈ high a c, f r s) = 0 :=
    sum_eq_zero fun r hr => sum_eq_zero (hz r hr)
  simp_rw [sum_split a c, sum_add_distrib, he, he']
  ring
lemma vanish (hh : Within N d) (hd : d ≤ z + 2*a.top + 18)
    (hq : q.Prime) (hz : z ≤ bin q) (hr : r.Prime) (h₁ : a.top ≤ bin r)
    (hs : s.Prime) (h₂ : a.top ≤ bin s) : Sharp.kernel C (arg N q r s) = 0 := by
  by_contra hk
  have := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hx : 0 < arg N q r s := by unfold arg; positivity
  have hlog : log (arg N q r s) = log q + log r + log s - log N := by
    unfold arg
    rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  have hy := ChenLoghat.shape_support (show ChenLoghat.shape (1-arg N q r s) ≠ 0 from
    fun h => hk (by simp [Sharp.kernel,h]))
  have h₃ := log_le_log hx (show arg N q r s ≤ 1-1/4 by linarith)
  have h₄ := Cell.log_four (show (0:ℝ)≤1/4 by norm_num) (by norm_num)
  unfold Cell.correction at h₄
  have h₅ : (d:ℝ) ≤ bin q + (bin r:ℝ) + bin s + 18 := by
    exact_mod_cast (by omega : d ≤ bin q + bin r + bin s + 18)
  linarith only [h₃,h₄,h₅,hlog,hh.high,(bin_log hq).1,(bin_log hr).1,(bin_log hs).1]
lemma fine_shift (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q.Prime) (hr : r.Prime) :
    ∃ e : ℕ, e ≤ u+1 ∧ ∃ b : ℕ, b < 16 ∧ ∀ s : ℕ, s.Prime →
    (↑(bin q + bin r + bin s + e : ℕ):ℝ)+(b:ℝ)/16-d ≤ 64*log (arg N q r s) ∧
    64*log (arg N q r s) ≤ (↑(bin q + bin r + bin s + e : ℕ):ℝ)+1+((b:ℝ)+1)/16-d := by
  let δ := (d:ℝ) - 64*log N + (64*log q - bin q) + (64*log r - bin r)
  have hu : 0 ≤ δ := by unfold δ; linarith [hh.high,bin_log hq,bin_log hr]
  have hu' : δ ≤ (u:ℝ)+2 := by unfold δ; linarith [hsl,bin_log hq,bin_log hr]
  have hu'' : ∃ e : ℕ, e ≤ u+1 ∧ (e:ℝ) ≤ δ ∧ δ ≤ e+1 := by
    by_cases he : (u:ℝ)+1 ≤ δ
    · exact ⟨u+1,le_rfl,by push_cast; exact he,by push_cast; linarith⟩
    exact ⟨⌊δ⌋₊,(Nat.floor_lt hu).mpr (show δ < ((u+1:ℕ):ℝ) by push_cast; linarith) |>.le,
      Nat.floor_le hu,(Nat.lt_floor_add_one δ).le⟩
  obtain ⟨e,he,ha,hb⟩ := hu''
  have hsub : ∃ b : ℕ, b < 16 ∧ (b:ℝ) ≤ 16*(δ-e) ∧ 16*(δ-e) ≤ (b:ℝ)+1 := by
    by_cases h : 15 ≤ 16*(δ-e)
    · exact ⟨15,by decide,by push_cast;linarith,by push_cast;linarith⟩
    have hu₀ : 0 ≤ 16*(δ-e) := by linarith
    exact ⟨⌊16*(δ-e)⌋₊,(Nat.floor_lt hu₀).mpr (by push_cast;linarith),
      Nat.floor_le hu₀,(Nat.lt_floor_add_one _).le⟩
  obtain ⟨b,hb₀,hb₁,hb₂⟩ := hsub
  refine ⟨e,he,b,hb₀,fun s hs => ?_⟩
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hs' := hs.pos
  have hx : log (arg N q r s) = log q + log r + log s - log N := by
    unfold arg
    rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  unfold δ at hb₁ hb₂
  rw [hx]
  push_cast
  constructor <;> linarith only [hb₁,hb₂,bin_log hs]
structure Layer (a : Plan) (u w n H : ℕ) (P : ℕ → ℕ) : Prop where
  start : 256 ≤ a.y
  inner : ∀ {t k j : ℕ} {g : ℕ → ℕ}, Good a.prior g → k < n → j ≤ u+2 →
    ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ a.y ≤ bin p ∧ bin p < a.top ∧ pass t (cls p) ∧ Allowed a.prior g p) →
      (∑ p ∈ s, 1/(p:ℝ) * (W w (k-j-(bin p-a.y)):ℝ)) ≤
        (Cmp.unit:ℝ) / E * Cmp.lane (P t) k
  outer : ∀ {t k : ℕ}, t < 105 → k < n → ∀ s : Finset ℕ,
    (∀ r ∈ s, r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top) →
    (∑ r ∈ s, 1/(r:ℝ) * (Cmp.lane (P (turn t (cls r))) (k-(bin r-a.y)):ℝ)) ≤
      1/(E:ℝ) * ((score t:ℝ)/15 * atN R H k)
theorem layer6 (h : Sieve a w n H) : Layer a 4 w n H (planned a w) :=
  ⟨h.sound.base.lo, fun hg hk hj => h.inner hg (hk.trans_le h.len) hj,
    fun ht hk => h.outer ht hk⟩
structure Frame (a : Plan) (c : Cell) (z d C n w v H u : ℕ) (P : ℕ → ℕ) : Prop where
  zlow : 188 ≤ z
  zupper : z ≤ 256
  eligible : Eligible a.prior
  valid : ∀ d ∈ a.prior, ∀ p : ℕ, p.Prime → z ≤ bin p → d < p
  short_spec : ∀ {N q : ℕ}, q ∈ c.short N → q.Prime ∧ z ≤ bin q ∧ bin q < d-2*a.y
  long_spec : ∀ {r : ℕ}, r ∈ c.long → r.Prime ∧ a.y ≤ bin r
  qhi : d ≤ 2*a.y+834
  sieve : Layer a u w n H P
  lim : d-z-2*a.y+1 ≤ n
  checked : Fine.Verified C w v
  full : d ≤ z + 2*a.top + 18
  start : 960 ≤ a.top
  order : a.y ≤ a.top
structure Tail (a : Plan) (n H H' : ℕ) (P F : ℕ → ℕ) : Prop where
  zero : F 0 = 0
  upper : ∀ t < 105, ∀ k < n, Cmp.lane (P t) k * 15 ≤ F k * score t
  join : ∀ k < n, atN R H k + 2*tailPrice a.top F (k-(a.top-a.y)) ≤ atN R H' k
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {a : Plan} {w n H : ℕ}
theorem layer4 (h : Sieve4 a w n H) : Layer a 2 w n H (planned4 a w) :=
  ⟨h.sound.base.lo, fun hg hk hj => h.inner hg (hk.trans_le h.len) hj,
    fun ht hk => h.outer ht hk⟩
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {a : Plan} {w n H B : ℕ}
theorem covered {P : ℕ → ℕ} (hp' : ∀ t, Cmp.Limited n small (P t))
    (hc : vec 1 (atN R B) n * 48 < Cmp.guard)
    (hP : ∀ t : Fin 105, Cmp.below n (P t.val * 15) (B * score t.val) = true) :
    ∀ t < 105, ∀ k < n, Cmp.lane (P t) k * 15 ≤ atN R B k * score t := by
  intro t ht k hk
  have hp : ∀ i < n, Cmp.lane (P t) i * 15 < Cmp.guard :=
    fun i hi => (Nat.mul_le_mul_right 15 (hp' t i hi)).trans_lt (by decide)
  have hs : ∀ i < n, Cmp.lane B i * score t < Cmp.guard := fun _ hi =>
    (Nat.mul_le_mul (sum_cap (atN R B) hi) (score_range t).2).trans_lt hc
  have hx : Cmp.Small n (P t * 15) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hp i hi).trans Cmp.guard_lt)]
    exact hp _ hu
  have hy : Cmp.Small n (B * score t) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hs i hi).trans Cmp.guard_lt)]
    exact hs _ hu
  have he := Cmp.below_spec hx hy (hP ⟨t,ht⟩) hk
  rw [Cmp.lane_mul hk (fun i hi => (hp i hi).trans Cmp.guard_lt),
    Cmp.lane_mul hk (fun i hi => (hs i hi).trans Cmp.guard_lt)] at he
  exact he
theorem cover (h : Sieve4 a w n H)
    (hc : vec 1 (atN R B) n * 48 < Cmp.guard)
    (hP : ∀ t : Fin 105, Cmp.below n (planned4 a w t.val * 15) (B * score t.val) = true) :
    ∀ t < 105, ∀ j < n, Cmp.lane (planned4 a w t) j * 15 ≤ atN R B j * score t :=
  covered (P:=planned4 a w)
    (fun t i hi => planned4_limit h.sound t i (hi.trans_le h.len)) hc hP
theorem cover6 (h : Sieve a w n H)
    (hc : vec 1 (atN R B) n * 48 < Cmp.guard)
    (hP : ∀ t : Fin 105, Cmp.below n (planned a w t.val * 15) (B * score t.val) = true) :
    ∀ t < 105, ∀ j < n, Cmp.lane (planned a w t) j * 15 ≤ atN R B j * score t :=
  covered (P:=planned a w)
    (fun t i hi => planned_limit h.sound t i (hi.trans_le h.len)) hc hP
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {a : Plan} {z d w v n H H' N q r s C u : ℕ} {c : Cell}
variable {P F : ℕ → ℕ}
variable (h : Frame a c z d C n w v H u P)
include h
set_option maxHeartbeats 5000000 in
theorem Frame.pair (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) (hr : r ∈ c.long) :
    loss a.prior N * (∑ s ∈ low a c, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      (N:ℝ)/q*((Cmp.unit:ℝ)/E^2) *
        (1/(r:ℝ) * Cmp.lane (P (turn (turn N q) (cls r)))
          (d-bin q-2*a.y-(bin r-a.y))) := by
  obtain ⟨hq,hz,-⟩ := h.short_spec hq
  obtain ⟨hr,hy⟩ := h.long_spec hr
  have hlo := h.sieve.start
  have ht := (turn_spec N q r hq (prime_seven hq (by have := h.zlow; omega))
    hr (prime_seven hr (by omega))).2
  obtain ⟨e,he,b,hb₀,he'⟩ := fine_shift hh hsl hq hr
  let k := d-bin q-2*a.y-(bin r-a.y)
  let t := turn N (q*r)
  let A := (low a c).filter (fun s => passes a.prior N (q*r*s))
  have ha (s : ℕ) (hs : s ∈ A) : s.Prime ∧ a.y ≤ bin s ∧ bin s < a.top ∧ pass t (cls s) := by
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨hs,hb'⟩ := mem_filter.mp hs
    obtain ⟨hp,hb⟩ := h.long_spec hs
    simp only [passes,Bool.and_eq_true] at hs'
    exact ⟨hp,hb,hb',ht s hs'.1⟩
  have hk : k < n := by have := h.lim; unfold k; omega
  have hmod : ∀ d ∈ a.prior, ¬ d ∣ q*r := by
    intro m hm
    have hp := (h.eligible.2 m hm).1
    rw [hp.dvd_mul,not_or]
    refine ⟨fun hq' => ?_,fun hr' => ?_⟩
    · have hle := h.valid m hm q hq hz
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hq'
      omega
    have hle := h.valid m hm r hr (by have := h.zupper; omega)
    have := (Nat.prime_dvd_prime_iff_eq hp hr).mp hr'
    omega
  have hm₁ (e : ℕ) (he : e ≤ u+2) : loss a.prior N * (∑ s ∈ A, 1/(s:ℝ) * (W w (k-e-(bin s-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (P t) k := by
    refine loss_bound h.eligible hmod A (fun _ hs => ?_) _ (by intro; positivity) ?_
    · have he' := (mem_filter.mp hs).2
      simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at he'
      exact he'.2
    intro g hg
    refine h.sieve.inner hg hk he _ ?_
    intro s hs
    obtain ⟨hs,hv⟩ := mem_filter.mp hs
    obtain ⟨hp,hb,hb',hm⟩ := ha s hs
    exact ⟨hp,hb,hb',hm,hv⟩
  let θ : ℝ := b / 15
  have ht₀ : 0 ≤ θ := by unfold θ; positivity
  have ht₁ : 0 ≤ 1-θ := by
    unfold θ
    linarith [show (b:ℝ) ≤ 15 by exact_mod_cast (by omega : b ≤ 15)]
  have hm : loss a.prior N * (∑ s ∈ A, 1/(s:ℝ) * ((1-θ)*(W w (k-e-(bin s-a.y)):ℝ) +
      θ*(W w (k-(e+1)-(bin s-a.y)):ℝ))) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (P t) k := by
    have hp := add_le_add (mul_le_mul_of_nonneg_left (hm₁ e (by omega)) ht₁)
      (mul_le_mul_of_nonneg_left (hm₁ (e+1) (by omega)) ht₀)
    simp only [mul_sum] at hp ⊢
    rw [← sum_add_distrib] at hp
    refine le_trans (le_of_eq ?_) (hp.trans_eq (by ring))
    exact sum_congr rfl fun s _ => by ring
  rw [← turn_mul]
  have hp : ∀ s, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s) =
      if passes a.prior N (q*r*s) then Sharp.kernel C (arg N q r s) else 0 := by
    intro s
    simp only [tested,mul_ite,mul_one,mul_zero]
  simp_rw [hp]
  rw [← sum_filter]
  have hn := hh.pos
  have hq' := hq.pos
  have hr' := hr.pos
  have hE := E_pos
  have hm' := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (N:ℝ)/q/r/E by positivity)
  refine le_trans ?_ (hm'.trans_eq (by unfold k; ring))
  rw [mul_left_comm _ (loss a.prior N)]
  apply mul_le_mul_of_nonneg_left _ (loss_pos _ _).le
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hb,-⟩ := ha s hs
  have hh := h.checked.win (by unfold arg; have := hs.pos; positivity) hb₀
    (he' s hs).1 (he' s hs).2
  rw [show d-(bin q+bin r+bin s+e) = k-e-(bin s-a.y) by unfold k; omega,
    show k-e-(bin s-a.y)-1 = k-(e+1)-(bin s-a.y) by omega] at hh
  unfold θ
  have hs' := hs.pos
  rw [arg,Nat.cast_mul,Nat.cast_mul] at hh
  field_simp at hh ⊢
  rw [arg,Nat.cast_mul,Nat.cast_mul]
  linarith only [hh]
set_option maxHeartbeats 1800000 in
theorem Frame.inside (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) :
    loss a.prior N * (∑ r ∈ low a c, ∑ s ∈ low a c, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H (d-z-2*a.y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have he : d-z-2*a.y-(bin q-z) = d-bin q-2*a.y := by omega
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have hm := h.sieve.outer (turn_lt N q) hk (low a c) (fun _ hr => by
    obtain ⟨hr,hl⟩ := mem_filter.mp hr
    obtain ⟨hp,hy⟩ := h.long_spec hr
    exact ⟨hp,hy,hl⟩)
  rw [turn_score N hp (prime_seven hp (by have := h.zlow; omega))] at hm
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hsl hq (mem_filter.mp hr).1) ?_
  rw [←mul_sum,he]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {a : Plan} {z d w v n H H' N q r s C u : ℕ} {c : Cell}
variable {P F : ℕ → ℕ}
variable (h : Frame a c z d C n w v H u P)
include h
set_option maxHeartbeats 1800000 in
lemma Frame.outer_high (G : GRH) (ht : Tail a n H H' P F)
    (hq : q ∈ c.short N) {k : ℕ} (hk : k < n) :
    (∑ r ∈ high a c, 1/(r:ℝ) * (Cmp.lane (P (turn (turn N q) (cls r))) (k-(bin r-a.y)):ℝ)) ≤
      1/(E:ℝ) * ((score N:ℝ)/15 * tailPrice a.top F (k-(a.top-a.y))) := by
  let j := k-(a.top-a.y)
  have hs : Above (high a c) a.top := fun r hr =>
    ⟨(h.long_spec (mem_filter.mp hr).1).1,le_of_not_gt (mem_filter.mp hr).2⟩
  have hb := weighted G hs h.start F ht.zero j
  have hE := E_pos
  have htp : (0:ℝ) ≤ (score N:ℝ)/15 := by positivity
  have hc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb htp)
    (show (0:ℝ) ≤ 1/E by positivity)
  refine le_trans ?_ hc
  rw [mul_sum,mul_sum]
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hp',hl⟩ := hs r hr
  have hg : 7 < r := prime_seven hp' (by have := h.start;omega)
  have hq' : 7 < q := prime_seven hp (by have := h.zlow;omega)
  have hm := ht.upper _ (turn_lt (turn N q) (cls r)) (k-(bin r-a.y)) (by omega)
  have he : turn (turn N q) (cls r) = turn (turn N q) r := by
    unfold turn cls
    conv_lhs => rw [Nat.mul_mod,←Nat.pow_mod]
    rw [←Nat.mul_mod]
  rw [he,turn_score _ hp' hg,turn_score _ hp hq',
    show k-(bin r-a.y)=j-(bin r-a.top) by have := h.order; unfold j;omega] at hm
  rw [he,show k-(bin r-a.y)=j-(bin r-a.top) by have := h.order; unfold j;omega]
  have h₁ : (Cmp.lane (P (turn (turn N q) r)) (j-(bin r-a.top)):ℝ)*15 ≤
      (F (j-(bin r-a.top)):ℝ)*score N := by exact_mod_cast hm
  have h₂ := hp'.pos
  field_simp
  linarith only [h₁]
set_option maxHeartbeats 1800000 in
theorem Frame.outside (G : GRH) (ht : Tail a n H H' P F)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) :
    loss a.prior N * (∑ r ∈ high a c, ∑ s ∈ low a c, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * tailPrice a.top F (d-bin q-2*a.y-(a.top-a.y))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have hm := h.outer_high G ht hq hk
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hr => h.pair hh hsl hq (mem_filter.mp hr).1) ?_
  rw [←mul_sum]
  have hE := E_pos
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
  have := hp.pos
  field_simp
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
variable {a : Plan} {z d w v n H H' N q r s C u : ℕ} {c : Cell}
variable {P F : ℕ → ℕ}
variable (h : Frame a c z d C n w v H u P)
include h
set_option maxHeartbeats 1800000 in
theorem Frame.short (G : GRH) (ht : Tail a n H H' P F)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) (hq : q ∈ c.short N) :
    loss a.prior N * (∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) *
        ((E:ℝ)/q * atN R H' (d-z-2*a.y-(bin q-z))) := by
  obtain ⟨hp,hz,-⟩ := h.short_spec hq
  let f (r s : ℕ) := Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)
  have hs : ∀ r s, f r s = f s r := by
    intro r s
    unfold f arg
    rw [Nat.mul_right_comm q r s]
  have hv : ∀ r ∈ high a c, ∀ s ∈ high a c, f r s = 0 := by
    intro r hr s hS
    obtain ⟨hr,hr'⟩ := mem_filter.mp hr
    obtain ⟨hS,hS'⟩ := mem_filter.mp hS
    unfold f
    rw [vanish hh h.full hp hz (h.long_spec hr).1 (le_of_not_gt hr')
      (h.long_spec hS).1 (le_of_not_gt hS'),zero_mul]
  have he : d-z-2*a.y-(bin q-z) = d-bin q-2*a.y := by omega
  have hk : d-bin q-2*a.y < n := by have := h.lim; omega
  have h₁ := h.inside hh hsl hq
  rw [he] at h₁
  have h₂ := h.outside G ht hh hsl hq
  have h₃ := Nat.cast_le (α:=ℝ) |>.mpr (ht.join _ hk)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃
    (show (0:ℝ) ≤ E/(q:ℝ) by positivity))
    (show (0:ℝ) ≤ (N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15) by positivity)
  change loss a.prior N * (∑ r ∈ c.long, ∑ s ∈ c.long, f r s) ≤ _
  rw [sym_split a c f hs hv,he]
  unfold f
  linarith only [h₁,h₂,h₄]
set_option maxHeartbeats 1800000 in
theorem Frame.net (G : GRH) (hb : Tail a n H H' P F)
    (hh : Within N d) (hsl : (d:ℝ) ≤ 64*log N + u) :
    loss a.prior N * (∑ q ∈ c.short N, ∑ r ∈ c.long, ∑ s ∈ c.long, Sharp.kernel C (arg N q r s) * tested a.prior N (q*r*s)) ≤
      ((N:ℝ) * ((Cmp.unit:ℝ)/E^4) * ((score N:ℝ)/15)) * Sharp.total z (d-z-2*a.y+1) H' := by
  have hz := h.zlow
  have hhi := h.qhi
  have hs : Above (c.short N) z := fun q hq => ⟨(h.short_spec hq).1,(h.short_spec hq).2.1⟩
  have ht : ∀ q ∈ c.short N, bin q-z < d-z-2*a.y+1-1 := by
    intro q hq
    obtain ⟨_,hp,hu⟩ := h.short_spec hq
    omega
  have ham := mass_fiber hs ht 1 (fun i => (atN R H' (d-z-2*a.y-i):ℝ))
  simp only [feeAt,ite_self,Nat.cast_one,mul_one,one_mul] at ham
  rw [mul_sum]
  refine le_trans (sum_le_sum fun _ hq => h.short G hb hh hsl hq) ?_
  rw [←mul_sum,ham,Sharp.total,vec_one,Nat.cast_sum]
  have he := E_pos
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
  rw [Nat.cast_mul,Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right
    (mass_bound (by omega) (by have := mem_range.mp hi; omega) hs) (by positivity)
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open Ext (Slice Rounding bin_start)
variable {a : Plan} {b : Slice} {i N r q y j n w v H H' u : ℕ} {P F : ℕ → ℕ}
def clock (b : Slice) (u i : ℕ) := 64*b.base + u*(i+1)
def cell (b : Slice) (u i : ℕ) : Cell :=
  ⟨b.z/16,b.y/16,b.base+(u:ℝ)*((i:ℝ)+1)/64,1/100000,by norm_num,
    by linarith [show (22:ℝ) ≤ b.base by exact_mod_cast b.lo,
      show 0 ≤ (u:ℝ)*((i:ℝ)+1)/64 by positivity],
    by gcongr; exact b.zy⟩
lemma clock_eq (b : Slice) (u i : ℕ) : 64*(cell b u i).b = clock b u i := by
  unfold clock cell
  push_cast
  ring
structure Packet (a : Plan) (b : Slice) (j n w v H H' u : ℕ) (P F : ℕ → ℕ) : Prop where
  zlow : 188 ≤ 4*b.z
  zupper : 4*b.z ≤ 256
  eligible : Eligible a.prior
  valid : ∀ d ∈ a.prior, ∀ p : ℕ, p.Prime → 4*b.z ≤ bin p → d < p
  start : Rounding (4*b.y) j = true
  align : a.y = 4*b.y
  lim : 64*(b.base+1) - 4*b.z - 2*a.y + 1 ≤ n
  full : 64*(b.base+1) ≤ 4*b.z + 2*a.top + 18
  qhi : 64*(b.base+1) ≤ 2*a.y+834
  sieve : Layer a u w n H P
  checked : Fine.Verified (b.base+1) w v
  cutoff : 960 ≤ a.top
  order : a.y ≤ a.top
  step : u ≤ 4
  tail : Tail a n H H' P F
variable (h : Packet a b j n w v H H' u P F)
include h
lemma Packet.short (hq : q ∈ (cell b u i).short N) :
    q.Prime ∧ 4*b.z ≤ bin q ∧ bin q < clock b u i - 2*a.y := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos ((cell b u i).b-2*(cell b u i).Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ (cell b u i).Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have he := clock_eq b u i
  dsimp [cell] at hw hx he
  have hs : 4*b.z < bin q+1 := by exact_mod_cast (show 4*(b.z:ℝ) < bin q+1 by linarith)
  have ht : bin q+2*a.y < clock b u i := by
    rw [h.align]
    exact_mod_cast (show (bin q:ℝ)+2*(4*(b.y:ℝ)) < clock b u i by linarith)
  exact ⟨hp,by omega,by omega⟩
lemma Packet.long (hr : r ∈ (cell b u i).long) : r.Prime ∧ a.y ≤ bin r := by
  obtain ⟨_,hp,ha,_⟩ := mem_filter.mp hr
  refine ⟨hp,?_⟩
  rw [h.align]
  apply bin_start h.start hp
  dsimp [cell] at ha
  push_cast
  linarith
theorem Packet.frame (hi : u*(i+1) ≤ 64) :
    Frame a (cell b u i) (4*b.z) (clock b u i) (b.base+1) n w v H u P := by
  have hm : clock b u i ≤ 64*(b.base+1) := by unfold clock; omega
  refine ⟨h.zlow,h.zupper,h.eligible,h.valid,fun hq => h.short hq,
    fun hr => h.long hr,hm.trans h.qhi,h.sieve,?_,h.checked,hm.trans h.full,h.cutoff,h.order⟩
  have := h.lim
  omega
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open Ext (Slice)
open SpectralChen.Intervals.Rows
variable {a : Plan} {b : Slice} {i N r q y j n w v H H' u m A D : ℕ} {P F : ℕ → ℕ}
def bill (b : Slice) (u i H m A D : ℕ) :=
  6*clock b u i*D*Cmp.unit*Sharp.total (4*b.z) (clock b u i-4*b.z-2*(4*b.y)+1) H*1000000 ≤
    64*4*A*E^4*m
set_option maxHeartbeats 2000000 in
lemma price_read (hd : 0 < D) (hb : bill b u i H m A D) :
    (cell b u i).b/4*((Cmp.unit:ℝ)/E^4)*Sharp.total (4*b.z) (clock b u i-4*b.z-2*(4*b.y)+1) H ≤
      ((m:ℝ)/1000000) * ((A:ℝ)/D) / 6 := by
  have hp := (Nat.cast_le (α:=ℝ)).mpr hb
  push_cast at hp
  have he := E_pos
  rw [←clock_eq] at hp
  field_simp
  linarith only [hp]
set_option maxHeartbeats 2600000 in
theorem Packet.reflection (h : Packet a b j n w v H H' u P F) (G : GRH)
    (hn : 4 ≤ N) (hi : u*(i+1) ≤ 64) (hd : 0 < D) (hb : bill b u i H' m A D)
    (hv : ((A:ℝ)/D) * ((score N:ℝ)/15) ≤ loss a.prior N * V N (exp (b.z/16)))
    (hl : (b.base:ℝ)+(u:ℝ)*(i:ℝ)/64 ≤ log N)
    (hu : log N ≤ (b.base:ℝ)+(u:ℝ)*((i:ℝ)+1)/64) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (b.z/16)), ChenLoghat.weight N p * triples (exp (b.y/16)) (N-p) / 2) ≤
      ((m:ℝ)/1000000) * B .first N (exp (b.z/16)) := by
  have hsl : (clock b u i:ℝ) ≤ 64*log N+u := by
    rw [←clock_eq]
    dsimp [cell]
    linarith only [hl]
  have hh : Within N (clock b u i) := by
    constructor
    · have hstep : (u:ℝ) ≤ 4 := by exact_mod_cast h.step
      linarith only [hsl,hstep]
    · rw [←clock_eq]
      dsimp [cell]
      linarith only [hu]
    · omega
  have hc : (cell b u i).b ≤ (↑(b.base+1:ℕ):ℝ) := by
    dsimp [cell]
    push_cast
    have hi' : (u:ℝ)*((i:ℝ)+1) ≤ 64 := by exact_mod_cast hi
    linarith only [hi']
  have hbase : (22:ℝ) ≤ b.base := by exact_mod_cast b.lo
  have hn' := size124 hn (by linarith [show (0:ℝ) ≤ (u:ℝ)*(i:ℝ)/64 by positivity])
  have hf := seqTest h.eligible (cell b u i) (by have := b.lo; omega : 22 ≤ b.base+1) hn' hc hu
  rw [Cell.qL_eq] at hf
  refine le_of_mul_le_mul_left ?_ (loss_pos a.prior N)
  refine le_trans (mul_le_mul_of_nonneg_left hf (loss_pos a.prior N).le) ?_
  rw [mul_left_comm (loss a.prior N) ((cell b u i).b/4)]
  have hhp := (cell b u i).bpos
  refine (mul_le_mul_of_nonneg_left ((h.frame hi).net G h.tail hh hsl) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (price_read hd hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left hv
    (by positivity : (0:ℝ) ≤ ((m:ℝ)/1000000)*(N:ℝ)/6)
  change _ ≤ loss a.prior N * (((m:ℝ)/1000000)*((N:ℝ)*V N (exp (b.z/16))/6))
  rw [h.align]
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Finset
section Envelope
def planned3 (a : Plan) (w t : ℕ) :=
  Cmp.trim a.width (Cmp.peak a.width (a.value w t) 3)
variable {a : Plan} {w k i : ℕ} (h : Ready a w)
include h
theorem planned3_limit (t : ℕ) :
    Cmp.Limited a.width small (planned3 a w t) :=
  Cmp.trim_le (Cmp.peak_bound (h.raw t).lim (by decide) 3) (by decide)
theorem planned3_zero (t : ℕ) :
    Cmp.lane (planned3 a w t) 0 = 0 := by
  have hu := h.raw t
  have hs := (Cmp.peak_bound hu.lim (by decide) 3).small (by decide)
  rw [planned3,Cmp.trim_eq hs h.base.width.1,
    Cmp.peak_zero hu.lim (by decide) h.base.width.1 hu.zero]
  decide
theorem planned3_spec (t : ℕ) (hk : k < a.width) (hj : i ≤ 3) :
    Cmp.lane (a.value w t) (k-i) ≤ Cmp.lane (planned3 a w t) k * Cmp.unit := by
  by_cases hj' : i ≤ k
  · have hw := h.raw t
    have hs := (Cmp.peak_bound hw.lim (by decide) 3).small (by decide)
    exact (Cmp.peak_lower hw.lim (by decide) hk hj hj').trans (Cmp.trim_lo hs hk)
  rw [Nat.sub_eq_zero_of_le (by omega : k ≤ i),(h.raw t).zero]
  exact Nat.zero_le _
end Envelope
variable {a : Plan} {w n H N q r i j k t u : ℕ}
def joint3Atom (a : Plan) (w t j : ℕ) := Ext.stripAt a.toData j * Cmp.clip a.width (planned3 a w (turn t j))
theorem term_eq3 (hv : Ready a w)  (hj : j < 105)
    (_hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (joint3Atom a w t j) k =
      ∑ i ∈ range a.len, Ext.prices a.toData j i * Cmp.lane (planned3 a w (turn t j)) (k-i) := by
  let x := planned3 a w (turn t j)
  have hx : Cmp.Limited a.width small x := planned3_limit hv (turn t j)
  have ha : vec 1 (Cmp.lane x) a.width ≤ a.width * small := by
    rw [vec_one]
    exact (sum_le_sum (s:=range a.width) (fun i hi => hx i (mem_range.mp hi))).trans
      (by simp)
  have hb := Nat.mul_le_mul (Ext.funds hv.base hj) ha
  rw [joint3Atom,Ext.stripAt,Ext.clipped,conv_lane _ _ _ _ _ (planned3_zero hv (turn t j))
    (hb.trans_lt ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right small hv.base.width.2)).trans_lt
      (by decide : 20000000000 * (1024 * small) < R)))]
  exact sum_congr rfl fun i _ => by rw [cutoff,ite_eq_left (by omega)]
theorem atom_bound3 (hv : Ready a w)  (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (joint3Atom a w t j) k ≤ singleCap := by
  rw [term_eq3 hv hj hz hk]
  refine le_trans ?_ (Nat.mul_le_mul_right small (Ext.funds hv.base hj))
  rw [vec_one,sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _
    (planned3_limit hv (turn t j) _ (by omega))
def joint3 (a : Plan) (w t : ℕ) := vec 1 (joint3Atom a w t) 105
theorem joint3_eq (hv : Ready a w)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (joint3 a w t) k =
      ∑ j ∈ range 105, ∑ i ∈ range a.len,
        Ext.prices a.toData j i * Cmp.lane (planned3 a w (turn t j)) (k-i) := by
  rw [joint3,(Ext.lane_sum (fun _ hj _ hi => atom_bound3 hv hj hz hi t) le_rfl hk).1]
  exact sum_congr rfl fun _ hj => term_eq3 hv (mem_range.mp hj) hz hk t
theorem joint3_cap (hv : Ready a w)
    (hz : lane32 w 0 = 0) (hk : k < a.width) (t : ℕ) :
    Cmp.lane (joint3 a w t) k * 15 < Cmp.guard :=
  (Nat.mul_le_mul_right 15 (Ext.lane_sum
    (f:=joint3Atom a w t) (fun _ hj _ hi => atom_bound3 hv hj hz hi t) le_rfl hk).2).trans_lt
    (by decide)
structure Sieve3 (a : Plan) (w n H : ℕ) : Prop where
  sound : Ready a w
  len : n ≤ a.width
  zero : lane32 w 0 = 0
  cap : vec 1 (atN R H) n * 48 < Cmp.guard
  bound : ∀ t : Fin 105, Cmp.below n (joint3 a w t.val * 15) (H * score t.val) = true
theorem Sieve3.spec (h : Sieve3 a w n H) (ht : t < 105) (hk : k < n) :
    Cmp.lane (joint3 a w t) k * 15 ≤ atN R H k * score t := by
  have hp : ∀ i < n, Cmp.lane (joint3 a w t) i * 15 < Cmp.guard :=
    fun _ hi => joint3_cap h.sound h.zero (hi.trans_le h.len) t
  have hs : ∀ i < n, Cmp.lane H i * score t < Cmp.guard := fun _ hi =>
    (Nat.mul_le_mul (sum_cap (atN R H) hi) (score_range t).2).trans_lt h.cap
  have hx : Cmp.Small n (joint3 a w t * 15) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hp i hi).trans Cmp.guard_lt)]
    exact hp _ hu
  have hy : Cmp.Small n (H * score t) := by
    intro u hu
    rw [Cmp.lane_mul hu (fun i hi => (hs i hi).trans Cmp.guard_lt)]
    exact hs _ hu
  have he := Cmp.below_spec hx hy (h.bound ⟨t,ht⟩) hk
  rw [Cmp.lane_mul hk (fun i hi => (hp i hi).trans Cmp.guard_lt),
    Cmp.lane_mul hk (fun i hi => (hs i hi).trans Cmp.guard_lt)] at he
  exact he
theorem Sieve3.outer (h : Sieve3 a w n H) (ht : t < 105) (hk : k < n) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime ∧ a.y ≤ bin r ∧ bin r < a.top) :
    (∑ r ∈ s, 1/(r:ℝ) * (Cmp.lane (planned3 a w (turn t (cls r))) (k-(bin r-a.y)):ℝ)) ≤
      1/(E:ℝ) * ((score t:ℝ)/15 * atN R H k) := by
  have he := h.spec ht hk
  have hc : (Cmp.lane (joint3 a w t) k:ℝ) * 15 ≤ (atN R H k:ℝ) * score t := by
    exact_mod_cast he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (Cmp.lane (joint3 a w t) k:ℝ) ≤ (score t:ℝ)/15 * atN R H k by linarith only [hc])
    (by positivity : (0:ℝ) ≤ 1/(E:ℝ)))
  rw [joint3_eq h.sound h.zero (hk.trans_le h.len),Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range 105) (g:=cls)
      (fun r _ => mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 105)))]
  refine sum_le_sum fun j hj => ?_
  let A := s.filter fun r => cls r = j
  have hA (r : ℕ) (hr : r ∈ A) := hs r (mem_filter.mp hr).1
  have hm : ∀ r ∈ A, bin r-a.y ∈ range a.len :=
    fun r hr => mem_range.mpr (by have := hA r hr; unfold Ext.Data.len; omega)
  rw [Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range a.len) (g:=fun r => bin r-a.y) hm]
  refine sum_le_sum fun i hi => ?_
  let U := A.filter fun r => bin r-a.y=i
  have hu (r : ℕ) (hr : r ∈ U) : r.Prime ∧ cls r = j ∧ bin r=a.y+i := by
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    exact ⟨(hA r hr).1,(mem_filter.mp hr).2,by have := hA r hr; omega⟩
  have hb : ∑ r ∈ U, 1/(r:ℝ) ≤ (Ext.prices a.toData j i:ℝ)/E := by
    apply h.sound.base.band i (mem_range.mp hi) j
    intro r hr
    obtain ⟨hp,he,hb⟩ := hu r hr
    rw [←hb]
    exact ⟨hp,he,bin_exp hp⟩
  rw [Nat.cast_mul,←mul_assoc,one_div,inv_mul_eq_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [(hu r hr).2.1,(mem_filter.mp hr).2]
theorem Sieve3.inner {f : ℕ → ℕ} (hf : Good a.prior f)
    (h : Sieve3 a w n H) (hk : k < a.width) (hj : j ≤ 3) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ a.y ≤ bin p ∧ bin p < a.top ∧ pass t (cls p) ∧
      Allowed a.prior f p) :
    (∑ p ∈ s, 1/(p:ℝ) * (W w (k-j-(bin p-a.y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (planned3 a w t) k := by
  have he := planned3_spec h.sound t hk hj
  have hc := h.sound.bound hf (by omega : k-j<a.width) s hs
  have hm := hc.trans (Nat.cast_le.mpr he)
  rw [Nat.cast_mul,mul_comm _ (Cmp.unit:ℝ)] at hm
  rw [div_mul_eq_mul_div,le_div_iff₀ E_pos]
  exact hm
lemma Sieve3.f0 (h : Sieve3 a w n H) (t : ℕ) :
    Cmp.lane (planned3 a w t) 0 = 0 := planned3_zero h.sound t
theorem layer3 (h : Sieve3 a w n H) : Layer a 1 w n H (planned3 a w) :=
  ⟨h.sound.base.lo, fun hg hk hj => h.inner hg (hk.trans_le h.len) hj,
    fun ht hk => h.outer ht hk⟩
theorem cover3 {B : ℕ} (h : Sieve3 a w n H)
    (hc : vec 1 (atN R B) n * 48 < Cmp.guard)
    (hP : ∀ t : Fin 105, Cmp.below n (planned3 a w t.val * 15) (B * score t.val) = true) :
    ∀ t < 105, ∀ j < n, Cmp.lane (planned3 a w t) j * 15 ≤ atN R B j * score t :=
  covered (P:=planned3 a w)
    (fun t i hi => planned3_limit h.sound t i (hi.trans_le h.len)) hc hP
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Long
open Real Finset SpectralChen.Intervals.Rows.Ordered SignedReflection.Targets
open Ext (Slice)
open SpectralChen.Intervals.Rows
variable {a : Plan} {b : Slice} {i N r q y j n w v H H' u m A D : ℕ} {P F : ℕ → ℕ}
def fineRounding (y j : ℕ) :=
  decide (y < 1024 ∧ 100000*j*Seq.high y < 99999*S*S ∧ S*S < (j+1)*Seq.low y)
set_option maxHeartbeats 2200000 in
theorem fine_start (h : fineRounding y j = true) (hp : r.Prime)
    (hr : (y:ℝ)/64-1/100000 < log r) : y ≤ bin r := by
  simp only [fineRounding,decide_eq_true_eq] at h
  have hs := mul_pos S_pos S_pos
  have hd := Seq.split_approx h.1
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hp.pos
  have h₁ : exp (-(1/100000)) < (r:ℝ)*exp (-(y/64)) := by
    have hh := mul_lt_mul_of_pos_right ((lt_log_iff_exp_lt hr').mp hr) (exp_pos (-(y/64)))
    rw [←exp_add] at hh
    convert hh using 2
    ring
  have h₂ : j < r := by
    by_contra! hf
    have he : (r:ℝ) ≤ j := by exact_mod_cast hf
    have hh := (Real.add_one_le_exp (-(1/100000))).trans_lt
      (h₁.trans_le (mul_le_mul he hd.2 (exp_pos _).le (by positivity)))
    rw [←mul_div_assoc,lt_div_iff₀ hs] at hh
    have h₃ := (Nat.cast_lt (α:=ℝ)).mpr h.2.1
    push_cast at h₃ hh
    linarith only [h₃,hh]
  have h₃ := (Nat.cast_lt (α:=ℝ)).mpr h.2.2
  have h₄ : 1 < (r:ℝ)*exp (-(y/64)) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul (Nat.cast_le.mpr (Nat.succ_le_of_lt h₂)) hd.1
      (by positivity) (by positivity))
    rw [←mul_div_assoc,lt_div_iff₀ hs,one_mul,←Nat.cast_mul,←Nat.cast_mul]
    exact h₃
  rw [exp_neg,←div_eq_mul_inv,one_lt_div (exp_pos _)] at h₄
  have h₅ := (lt_log_iff_exp_lt hr').mpr h₄
  have h₆ : y < bin r+1 := by
    exact_mod_cast (show (y:ℝ) < bin r+1 by linarith [bin_log hp])
  omega
theorem fineRounding168 : fineRounding 672 36315 = true := by decide +kernel
structure FinePacket (a : Plan) (b : Slice) (j n w v H H' u : ℕ) (P F : ℕ → ℕ) : Prop where
  zlow : 188 ≤ 4*b.z
  zupper : 4*b.z ≤ 256
  eligible : Eligible a.prior
  valid : ∀ d ∈ a.prior, ∀ p : ℕ, p.Prime → 4*b.z ≤ bin p → d < p
  start : fineRounding (4*b.y) j = true
  align : a.y = 4*b.y
  lim : 64*(b.base+1) - 4*b.z - 2*a.y + 1 ≤ n
  full : 64*(b.base+1) ≤ 4*b.z + 2*a.top + 18
  qhi : 64*(b.base+1) ≤ 2*a.y+834
  sieve : Layer a u w n H P
  checked : Fine.Verified (b.base+1) w v
  cutoff : 960 ≤ a.top
  order : a.y ≤ a.top
  step : u ≤ 4
  tail : Tail a n H H' P F
variable (h : FinePacket a b j n w v H H' u P F)
include h
lemma FinePacket.short (hq : q ∈ (cell b u i).short N) :
    q.Prime ∧ 4*b.z ≤ bin q ∧ bin q < clock b u i - 2*a.y := by
  obtain ⟨hb,hp,hz,-⟩ := mem_filter.mp hq
  have hu := Nat.floor_le (exp_pos ((cell b u i).b-2*(cell b u i).Y)).le
  have hx := (log_le_iff_le_exp (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr
    ((show (q:ℝ) ≤ (cell b u i).Q by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hb)).trans hu)
  have hw := (lt_log_iff_exp_lt (show (0:ℝ) < q by exact_mod_cast hp.pos)).mpr hz
  obtain ⟨ha,hb'⟩ := bin_log hp
  have he := clock_eq b u i
  dsimp [cell] at hw hx he
  have hs : 4*b.z < bin q+1 := by exact_mod_cast (show 4*(b.z:ℝ) < bin q+1 by linarith)
  have ht : bin q+2*a.y < clock b u i := by
    rw [h.align]
    exact_mod_cast (show (bin q:ℝ)+2*(4*(b.y:ℝ)) < clock b u i by linarith)
  exact ⟨hp,by omega,by omega⟩
lemma FinePacket.long (hr : r ∈ (cell b u i).long) : r.Prime ∧ a.y ≤ bin r := by
  obtain ⟨_,hp,ha,_⟩ := mem_filter.mp hr
  refine ⟨hp,?_⟩
  rw [h.align]
  apply fine_start h.start hp
  dsimp [cell] at ha
  push_cast
  linarith
theorem FinePacket.frame (hi : u*(i+1) ≤ 64) :
    Frame a (cell b u i) (4*b.z) (clock b u i) (b.base+1) n w v H u P := by
  have hm : clock b u i ≤ 64*(b.base+1) := by unfold clock; omega
  refine ⟨h.zlow,h.zupper,h.eligible,h.valid,fun hq => h.short hq,
    fun hr => h.long hr,hm.trans h.qhi,h.sieve,?_,h.checked,hm.trans h.full,h.cutoff,h.order⟩
  have := h.lim
  omega
set_option maxHeartbeats 2600000 in
theorem FinePacket.reflection (G : GRH)
    (hn : 4 ≤ N) (hi : u*(i+1) ≤ 64) (hd : 0 < D) (hb : bill b u i H' m A D)
    (hv : ((A:ℝ)/D) * ((score N:ℝ)/15) ≤ loss a.prior N * V N (exp (b.z/16)))
    (hl : (b.base:ℝ)+(u:ℝ)*(i:ℝ)/64 ≤ log N)
    (hu : log N ≤ (b.base:ℝ)+(u:ℝ)*((i:ℝ)+1)/64) :
    (∑ p ∈ SpectralChen.Intervals.Rows.rows .first N (exp (b.z/16)), ChenLoghat.weight N p * triples (exp (b.y/16)) (N-p) / 2) ≤
      ((m:ℝ)/1000000) * B .first N (exp (b.z/16)) := by
  have hsl : (clock b u i:ℝ) ≤ 64*log N+u := by
    rw [←clock_eq]
    dsimp [cell]
    linarith only [hl]
  have hh : Within N (clock b u i) := by
    constructor
    · have hstep : (u:ℝ) ≤ 4 := by exact_mod_cast h.step
      linarith only [hsl,hstep]
    · rw [←clock_eq]
      dsimp [cell]
      linarith only [hu]
    · omega
  have hc : (cell b u i).b ≤ (↑(b.base+1:ℕ):ℝ) := by
    dsimp [cell]
    push_cast
    have hi' : (u:ℝ)*((i:ℝ)+1) ≤ 64 := by exact_mod_cast hi
    linarith only [hi']
  have hbase : (22:ℝ) ≤ b.base := by exact_mod_cast b.lo
  have hn' := size124 hn (by linarith [show (0:ℝ) ≤ (u:ℝ)*(i:ℝ)/64 by positivity])
  have hf := seqTest h.eligible (cell b u i) (by have := b.lo; omega : 22 ≤ b.base+1) hn' hc hu
  rw [Cell.qL_eq] at hf
  refine le_of_mul_le_mul_left ?_ (loss_pos a.prior N)
  refine le_trans (mul_le_mul_of_nonneg_left hf (loss_pos a.prior N).le) ?_
  rw [mul_left_comm (loss a.prior N) ((cell b u i).b/4)]
  have hhp := (cell b u i).bpos
  refine (mul_le_mul_of_nonneg_left ((h.frame hi).net G h.tail hh hsl) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (price_read hd hb)
    (by positivity : (0:ℝ) ≤ (N:ℝ) * ((score N:ℝ)/15))
  have h₂ := mul_le_mul_of_nonneg_left hv
    (by positivity : (0:ℝ) ≤ ((m:ℝ)/1000000)*(N:ℝ)/6)
  change _ ≤ loss a.prior N * (((m:ℝ)/1000000)*((N:ℝ)*V N (exp (b.z/16))/6))
  rw [h.align]
  linarith only [h₁,h₂]
end SignedReflection.Reciprocal.Micro.Joint.Seq.Long
end
end
