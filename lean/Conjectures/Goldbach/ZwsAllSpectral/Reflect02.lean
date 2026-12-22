import Conjectures.Goldbach.ZwsAll.Batch41
import Conjectures.Goldbach.ZwsAllSpectral.Seed

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

section
namespace SignedReflection.Reciprocal.Micro.Cmp
variable {x y z n i : ℕ}
def pick (n x y z : ℕ) := clip n z &&& (flags n x y * (B-1))
def greatest (n x y : ℕ) := pick n x y x + (clip n y - pick n x y y)
theorem pick_eq (hx : Small n x) (hy : Small n y) (hi : i < n) (z : ℕ) :
    lane (pick n x y z) i = if lane y i ≤ lane x i then lane z i else 0 := by
  have hs : ∀ j < n, lane (flags n x y) j * (B-1) < B := by
    intro j hj
    rw [lane_flags hx hy hj]
    split <;> simp [B,width]
  rw [pick,lane_and,lane_mul hi hs,lane_clip hi,lane_flags hx hy hi]
  split
  · rw [Nat.one_mul]
    change lane z i &&& (2^width-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (lane_lt _ _)
  · simp
theorem greatest_eq (hx : Small n x) (hy : Small n y) (hi : i < n) :
    lane (greatest n x y) i = max (lane x i) (lane y i) := by
  have hr : pick n x y y ≤ clip n y := Nat.and_le_left
  have he : ∀ j < n, lane (pick n x y y) j ≤ lane (clip n y) j := by
    intro j hj
    rw [pick_eq hx hy hj,lane_clip hj]
    split <;> omega
  have ha : ∀ j < n, lane (pick n x y x) j + lane (clip n y-pick n x y y) j < B := by
    intro j hj
    rw [pick_eq hx hy hj,lane_sub hj hr he,lane_clip hj,pick_eq hx hy hj]
    split <;> simp [lane_lt]
  rw [greatest,lane_add hi ha,pick_eq hx hy hi,lane_sub hi hr he,lane_clip hi,
    pick_eq hx hy hi]
  split <;> omega
theorem lane_times (x i : ℕ) : lane (x*B) i = if i=0 then 0 else lane x (i-1) := by
  cases i
  · simp [lane_zero]
  · rw [lane_succ,Nat.mul_div_cancel _ bp]
    simp
def peak (n x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => greatest n x (peak n x j * B)
def Limited (n cap x : ℕ) := ∀ i < n, lane x i ≤ cap
variable {c : ℕ}
theorem Limited.small (h : Limited n c x) (hc : c < guard) : Small n x :=
  fun _ hi => (h _ hi).trans_lt hc
theorem Limited.times (h : Limited n c x) : Limited n c (x*B) := by
  intro j hj
  rw [lane_times]
  split
  · omega
  exact h _ (by omega)
theorem peak_bound (h : Limited n c x) (hc : c < guard) (j : ℕ) :
    Limited n c (peak n x j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro i hi
    rw [peak,greatest_eq (h.small hc) (ih.times.small hc) hi]
    exact max_le (h _ hi) (ih.times _ hi)
theorem peak_zero (h : Limited n c x) (hc : c < guard) (hn : 0 < n) (hx : lane x 0 = 0)
    (j : ℕ) : lane (peak n x j) 0 = 0 := by
  cases j with
  | zero => exact hx
  | succ j =>
    rw [peak,greatest_eq (h.small hc) ((peak_bound h hc j).times.small hc) hn,
      lane_times,hx]
    simp
theorem peak_lower (h : Limited n c x) (hc : c < guard) {j r : ℕ}
    (hi : i < n) (hr : r ≤ j) (hri : r ≤ i) : lane x (i-r) ≤ lane (peak n x j) i := by
  induction j generalizing i r with
  | zero => simp [show r=0 by omega,peak]
  | succ j ih =>
    rw [peak,greatest_eq (h.small hc) ((peak_bound h hc j).times.small hc) hi]
    cases r with
    | zero => exact le_max_left _ _
    | succ r =>
      refine le_trans ?_ (le_max_right _ _)
      rw [lane_times,ite_eq_right (by omega),show i-(r+1)=i-1-r by omega]
      exact ih (by omega) (by omega) (by omega)
def unit := 2^32
def trim (n x : ℕ) := down n 32 (x + fill n (unit-1))
theorem trim_eq (h : Small n x) (hi : i < n) :
    lane (trim n x) i = (lane x i + (unit-1)) / unit := by
  have hu : unit-1 < B := by decide
  have hs : ∀ j < n, lane x j + lane (fill n (unit-1)) j < B := by
    intro j hj
    rw [lane_fill hj hu,guard_sum]
    exact Nat.add_lt_add (h _ hj) (by decide)
  rw [trim,lane_down hi (by decide),lane_add hi hs,lane_fill hi hu]
  rfl
theorem trim_le (hx : Limited n c x) (hc : c < guard) :
    Limited n ((c+(unit-1))/unit) (trim n x) := by
  intro i hi
  rw [trim_eq (hx.small hc) hi]
  exact Nat.div_le_div_right (Nat.add_le_add_right (hx _ hi) _)
theorem trim_lo (hx : Small n x) (hi : i < n) :
    lane x i ≤ lane (trim n x) i * unit := by
  rw [trim_eq hx hi]
  have h₀ := Nat.mod_lt (lane x i + (unit-1)) (by decide : 0 < unit)
  have h₁ := Nat.mod_add_div (lane x i + (unit-1)) unit
  rw [Nat.mul_comm unit] at h₁
  have : 0 < unit := by decide
  omega
end SignedReflection.Reciprocal.Micro.Cmp
end
section
namespace SignedReflection.Reciprocal.Micro.Joint
open Finset
variable {y w t j n k : ℕ}
def cutoff (g : ℕ → ℕ) (b i : ℕ) := if i < b then g i else 0
lemma conv_lane (f g : ℕ → ℕ) (a b k : ℕ) (hz : g 0 = 0)
    (hc : vec 1 f a * vec 1 g b < R) :
    Cmp.lane (vec R f a * vec R g b) k =
      ∑ i ∈ range a, f i * cutoff g b (k-i) := by
  change atN R _ _ = _
  rw [vec_prod (by decide : 0 < R) f g a b k hc]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : k-i < b
  · rw [cutoff,ite_eq_left h,sum_eq_single_of_mem (k-i) (mem_range.mpr h)]
    · split
      · rfl
      · rw [show k-i = 0 by omega,hz,mul_zero]
    · intro j _ hj
      exact ite_eq_right (by omega)
  · rw [cutoff,ite_eq_right h,mul_zero]
    exact sum_eq_zero (fun j hj => ite_eq_right (by have := mem_range.mp hj; omega))
def packet (y w t : ℕ) := shifted y t * vec R (lane32 w) 128
def limit := 20000000000 * (128*2^32)
def small := (limit+(Cmp.unit-1))/Cmp.unit
def curve (y w t : ℕ) := Cmp.trim 512 (Cmp.peak 512 (packet y w t) 5)
def W (w : ℕ) := cutoff (lane32 w) 128
theorem win_cap (w : ℕ) : vec 1 (lane32 w) 128 ≤ 128*2^32 := by
  rw [vec_one]
  exact (sum_le_sum (s:=range 128) (fun i _ => (lane32_lt w i).le)).trans (by simp)
theorem packet_limit (hl : 256 ≤ y) (hu : y ≤ 834) (ht : t < 105) (w : ℕ) :
    Cmp.Limited 512 limit (packet y w t) := by
  have hs := shifted_spec ht hl hu
  have hc := Nat.mul_le_mul hs.2 (win_cap w)
  intro i _
  unfold packet
  rw [hs.1]
  change atN R _ _ ≤ _
  rw [vec_prod (by decide : 0 < R) _ _ _ _ _ (hc.trans_lt (by decide : limit < R))]
  apply le_trans _ hc
  rw [vec_one,vec_one,sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
theorem packet_eq (hl : 256 ≤ y) (hu : y ≤ 834) (ht : t < 105)
    (hz : lane32 w 0 = 0) (k : ℕ) :
    Cmp.lane (packet y w t) k =
      ∑ i ∈ range (834-y), masked t (y+i) * W w (k-i) := by
  have hs := shifted_spec ht hl hu
  have hc := Nat.mul_le_mul hs.2 (win_cap w)
  rw [packet,hs.1,conv_lane _ _ _ _ _ hz (hc.trans_lt (by decide : limit < R))]
  rfl
theorem packet_zero (hl : 256 ≤ y) (hu : y ≤ 834) (ht : t < 105)
    (hz : lane32 w 0 = 0) : Cmp.lane (packet y w t) 0 = 0 := by
  rw [packet_eq hl hu ht hz]
  simp [W,cutoff,hz]
theorem curve_limit (hl : 256 ≤ y) (hu : y ≤ 834) (ht : t < 105) (w : ℕ) :
    Cmp.Limited 512 small (curve y w t) :=
  Cmp.trim_le (Cmp.peak_bound (packet_limit hl hu ht w) (by decide) 5) (by decide)
theorem curve_zero (hl : 256 ≤ y) (hu : y ≤ 834) (ht : t < 105)
    (hz : lane32 w 0 = 0) : Cmp.lane (curve y w t) 0 = 0 := by
  have h := packet_limit hl hu ht w
  have hs := (Cmp.peak_bound h (by decide) 5).small (by decide)
  rw [curve,Cmp.trim_eq hs (by decide),
    Cmp.peak_zero h (by decide) (by decide) (packet_zero hl hu ht hz)]
  decide
theorem curve_spec (hl : 256 ≤ y) (hu : y ≤ 834) (ht : t < 105)
    (hz : lane32 w 0 = 0) (hk : k < 512) (hj : j ≤ 5) :
    (∑ i ∈ range (834-y), masked t (y+i) * W w (k-j-i)) ≤
      Cmp.lane (curve y w t) k * Cmp.unit := by
  rw [← packet_eq hl hu ht hz]
  by_cases hj' : j ≤ k
  · have h := packet_limit hl hu ht w
    have hs := (Cmp.peak_bound h (by decide) 5).small (by decide)
    exact (Cmp.peak_lower h (by decide) hk hj hj').trans (Cmp.trim_lo hs hk)
  rw [Nat.sub_eq_zero_of_le (by omega : k ≤ j),packet_zero hl hu ht hz]
  exact Nat.zero_le _
end SignedReflection.Reciprocal.Micro.Joint
end
section
namespace SignedReflection.Reciprocal.Micro.Joint
open Finset
variable {y w t j n k : ℕ}
def prices (y j i : ℕ) := lane (box (y+i)) j
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32768 in
theorem money : vec 1 (fun i => raw (256+i)) 578 ≤ 20000000000 := by decide +kernel
theorem funds (hl : 256 ≤ y) (hu : y ≤ 834) (hj : j < 105) :
    vec 1 (prices y j) (834-y) ≤ 20000000000 := by
  let f := fun i => raw (256+i)
  have h := vec_tail f (y-256) (834-y)
  rw [show y-256+(834-y)=578 by omega] at h
  refine le_trans ?_ (h.trans money)
  rw [vec_one,vec_one]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [show f (y-256+i) = raw (y+i) by unfold f;congr 1; omega,
    raw_eq (by omega) (by omega)]
  exact single_le_sum (f:=lane (box (y+i))) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
def stripAt (y j : ℕ) := vec R (prices y j) (834-y)
def jointAtom (y w t j : ℕ) :=
  stripAt y j * Cmp.clip 512 (curve y w (turn t j))
theorem clipped (x : ℕ) : Cmp.clip 512 x = vec R (Cmp.lane x) 512 := by
  suffices h : ∀ w : ℕ, Cmp.clip w x = vec R (Cmp.lane x) w from h 512
  intro w
  change _ = vec R (atN R x) w
  rw [vec_read,Cmp.clip,Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.pow_mul]
  rfl
theorem turn_lt (t j : ℕ) : turn t j < 105 :=
  Nat.mod_lt _ (by decide : 0 < 105)
theorem term_eq (hl : 256 ≤ y) (hu : y ≤ 834) (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < 512) (t : ℕ) :
    Cmp.lane (jointAtom y w t j) k =
      ∑ i ∈ range (834-y), prices y j i * Cmp.lane (curve y w (turn t j)) (k-i) := by
  let x := curve y w (turn t j)
  have hx : Cmp.Limited 512 small x := curve_limit hl hu (turn_lt _ _) w
  have ha : vec 1 (Cmp.lane x) 512 ≤ 512 * small := by
    rw [vec_one]
    exact (sum_le_sum (s:=range 512) (fun i hi => hx i (mem_range.mp hi))).trans
      (by simp)
  have hb := Nat.mul_le_mul (funds hl hu hj) ha
  rw [jointAtom,stripAt,clipped,conv_lane _ _ _ _ _ (curve_zero hl hu (turn_lt _ _) hz)
    (hb.trans_lt (by decide : 20000000000 * (512 * small) < R))]
  exact sum_congr rfl fun i _ => by rw [cutoff,ite_eq_left (by omega)]
def singleCap := 20000000000 * small
theorem atom_bound (hl : 256 ≤ y) (hu : y ≤ 834) (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < 512) (t : ℕ) :
    Cmp.lane (jointAtom y w t j) k ≤ singleCap := by
  rw [term_eq hl hu hj hz hk]
  refine le_trans ?_ (Nat.mul_le_mul_right small (funds hl hu hj))
  rw [vec_one,sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _
    (curve_limit hl hu (turn_lt _ _) w _ (by omega))
theorem lane_sum {f : ℕ → ℕ}
    (hf : ∀ j < n, ∀ k < 512, Cmp.lane (f j) k ≤ singleCap)
    (hn : n ≤ 105) (hk : k < 512) :
    Cmp.lane (vec 1 f n) k = ∑ j ∈ range n, Cmp.lane (f j) k ∧
    Cmp.lane (vec 1 f n) k ≤ n*singleCap := by
  induction n generalizing k with
  | zero => simp [vec,Cmp.lane]
  | succ n ih =>
    have hh : ∀ {i : ℕ}, i < 512 → Cmp.lane (vec 1 f n) i =
        ∑ j ∈ range n, Cmp.lane (f j) i ∧ Cmp.lane (vec 1 f n) i ≤ n*singleCap :=
      fun {_} hi => ih (fun j hj => hf j (by omega)) (by omega) hi
    have hu : ∀ i < 512, Cmp.lane (vec 1 f n) i + Cmp.lane (f n) i < Cmp.B := by
      intro i hi
      have h := Nat.add_le_add (hh hi).2 (hf n (by omega) i hi)
      rw [← Nat.succ_mul] at h
      exact (h.trans (Nat.mul_le_mul_right _ hn)).trans_lt (by decide)
    rw [vec,one_pow,mul_one,Cmp.lane_add hk hu,sum_range_succ,Nat.succ_mul]
    exact ⟨by rw [(hh hk).1],Nat.add_le_add (hh hk).2 (hf n (by omega) _ hk)⟩
def joint (y w t : ℕ) := vec 1 (jointAtom y w t) 105
theorem joint_eq (hl : 256 ≤ y) (hu : y ≤ 834)
    (hz : lane32 w 0 = 0) (hk : k < 512) (t : ℕ) :
    Cmp.lane (joint y w t) k =
      ∑ j ∈ range 105, ∑ i ∈ range (834-y),
        prices y j i * Cmp.lane (curve y w (turn t j)) (k-i) := by
  rw [joint,(lane_sum (fun _ hj _ hi => atom_bound hl hu hj hz hi t) le_rfl hk).1]
  exact sum_congr rfl fun _ hj => term_eq hl hu (mem_range.mp hj) hz hk t
theorem joint_cap (hl : 256 ≤ y) (hu : y ≤ 834)
    (hz : lane32 w 0 = 0) (hk : k < 512) (t : ℕ) :
    Cmp.lane (joint y w t) k * 15 < Cmp.guard :=
  (Nat.mul_le_mul_right 15 (lane_sum
    (f:=jointAtom y w t) (fun _ hj _ hi => atom_bound hl hu hj hz hi t) le_rfl hk).2).trans_lt
    (by decide)
end SignedReflection.Reciprocal.Micro.Joint
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint
open Finset
variable {y w n H N q r i j k t : ℕ}
structure Sieve (y w n H : ℕ) : Prop where
  lo : 256 ≤ y
  hi : y ≤ 834
  len : n ≤ 512
  zero : lane32 w 0 = 0
  cap : vec 1 (atN R H) n * 48 < Cmp.guard
  bound : ∀ t : Fin 105, Cmp.below n (joint y w t.val * 15) (H * score t.val) = true
theorem Sieve.spec (h : Sieve y w n H) (ht : t < 105) (hk : k < n) :
    Cmp.lane (joint y w t) k * 15 ≤ atN R H k * score t := by
  have hp : ∀ i < n, Cmp.lane (joint y w t) i * 15 < Cmp.guard :=
    fun _ hi => joint_cap h.lo h.hi h.zero (hi.trans_le h.len) t
  have hs : ∀ i < n, Cmp.lane H i * score t < Cmp.guard := fun _ hi =>
    (Nat.mul_le_mul (sum_cap (atN R H) hi) (score_range t).2).trans_lt h.cap
  have hx : Cmp.Small n (joint y w t * 15) := by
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
theorem turn_mul (N q r : ℕ) : turn N (q*r) = turn (turn N q) (cls r) := by
  simp only [turn,cls,mul_pow,←Nat.mul_assoc]
  conv_rhs => rw [Nat.mul_mod,Nat.mod_mod,←Nat.pow_mod]
  rw [←Nat.mul_mod]
theorem turn_score (N : ℕ) (hp : q.Prime) (hq : 7 < q) : score (turn N q) = score N := by
  have hh (p : ℕ) (h : p.Prime) (hd : p ∣ 105) (h₁ : p ≤ 7) :
      turn N q  %  p = 0 ↔ N  %  p = 0 := by
    rw [turn,cls,Nat.mod_mod_of_dvd _ hd,←Nat.dvd_iff_mod_eq_zero,
      ←Nat.dvd_iff_mod_eq_zero,h.dvd_mul]
    have hn : ¬p ∣ q^11 := by
      intro he
      have := (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow he)
      omega
    simp [hn]
  simp only [score,hh 3 (by decide) (by decide) (by decide),
    hh 5 (by decide) (by decide) (by decide),hh 7 (by decide) (by decide) (by decide)]
theorem Sieve.outer (h : Sieve y w n H) (ht : t < 105) (hk : k < n) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime ∧ y ≤ bin r ∧ bin r < 834) :
    (∑ r ∈ s, 1/(r:ℝ) * (Cmp.lane (curve y w (turn t (cls r))) (k-(bin r-y)):ℝ)) ≤
      1/(E:ℝ) * ((score t:ℝ)/15 * atN R H k) := by
  have he := h.spec ht hk
  have hc : (Cmp.lane (joint y w t) k:ℝ) * 15 ≤ (atN R H k:ℝ) * score t := by
    exact_mod_cast he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (Cmp.lane (joint y w t) k:ℝ) ≤ (score t:ℝ)/15 * atN R H k by linarith only [hc])
    (by positivity : (0:ℝ) ≤ 1/(E:ℝ)))
  rw [joint_eq h.lo h.hi h.zero (hk.trans_le h.len),Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range 105) (g:=cls)
      (fun r _ => mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 105)))]
  refine sum_le_sum fun j hj => ?_
  let A := s.filter fun r => cls r = j
  have hA (r : ℕ) (hr : r ∈ A) := hs r (mem_filter.mp hr).1
  have hm : ∀ r ∈ A, bin r-y ∈ range (834-y) :=
    fun r hr => mem_range.mpr (by have := hA r hr; omega)
  rw [Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range (834-y)) (g:=fun r => bin r-y) hm]
  refine sum_le_sum fun i hi => ?_
  let U := A.filter fun r => bin r-y=i
  have hu (r : ℕ) (hr : r ∈ U) : r.Prime ∧ cls r = j ∧ bin r=y+i := by
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    exact ⟨(hA r hr).1,(mem_filter.mp hr).2,by have := hA r hr; omega⟩
  have hb : ∑ r ∈ U, 1/(r:ℝ) ≤ (prices y j i:ℝ)/E := by
    apply box_band (by have := h.lo; omega) (by have := mem_range.mp hi; omega)
    intro r hr
    obtain ⟨hp,he,hb⟩ := hu r hr
    rw [←hb]
    exact ⟨hp,he,bin_exp hp⟩
  rw [Nat.cast_mul,←mul_assoc,one_div,inv_mul_eq_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [(hu r hr).2.1,(mem_filter.mp hr).2]
theorem Sieve.inner (h : Sieve y w n H) (ht : t < 105) (hk : k < 512) (hj : j ≤ 5)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ y ≤ bin p ∧ bin p < 834 ∧ pass t (cls p)) :
    (∑ p ∈ s, 1/(p:ℝ) * (W w (k-j-(bin p-y)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (curve y w t) k := by
  have he := curve_spec h.lo h.hi ht h.zero hk hj
  have hg : (∑ i ∈ range (834-y), (masked t (y+i):ℝ) * W w (k-j-i)) ≤
      (Cmp.lane (curve y w t) k:ℝ) * Cmp.unit := by exact_mod_cast he
  have hp := E_pos
  rw [div_mul_eq_mul_div,mul_comm (Cmp.unit:ℝ)]
  refine le_trans ?_ (div_le_div_of_nonneg_right hg hp.le)
  rw [sum_div,←sum_fiberwise_of_maps_to (t:=range (834-y)) (g:=fun p => bin p-y)
    (fun p h => mem_range.mpr (by have := hs p h; omega))]
  refine sum_le_sum fun i hi => ?_
  let U := group s y i
  have hu (p : ℕ) (hp : p ∈ U) : p.Prime ∧ bin p = y+i ∧ pass t (cls p) := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hy,-,hp'⟩ := hs p hp
    exact ⟨hp,by omega,hp'⟩
  have hb : ∑ p ∈ U, 1/(p:ℝ) ≤ (masked t (y+i):ℝ)/E := by
    apply masked_bound (by have := h.lo;omega) (by have := mem_range.mp hi;omega)
    intro p hp
    obtain ⟨hp,he,hpass⟩ := hu p hp
    rw [←he]
    exact ⟨hp,hpass,bin_exp hp⟩
  rw [←div_mul_eq_mul_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun p hp => by rw [(mem_filter.mp hp).2]
end SignedReflection.Reciprocal.Micro.Joint
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint
open Real ChenLoghat
variable {y x u b : ℝ}
def rise (y : ℝ) := (1-y)/√y * log (4*y)
lemma log55 (hy : 0 < y) (hu : y ≤ 0.43302) : log (4*y) ≤ 0.55 := by
  apply (log_le_iff_le_exp (by positivity)).mpr
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.55) 6)
  norm_num [Finset.sum_range_succ,Nat.factorial]
  linarith
lemma rise_le (h₁ : 1/4 < y) (h₂ : y ≤ b) (h₃ : b ≤ 0.43302) : rise y ≤ rise b := by
  have hy : 0 < y := by linarith
  have hb := hy.trans_le h₂
  have hp : 0 ≤ log (4*y) := log_nonneg (by linarith)
  have hu := Real.sqrt_le_sqrt h₂
  have hr : √b * √y ≤ b := by
    simpa only [←sq, Real.sq_sqrt hb.le] using mul_le_mul_of_nonneg_left hu (sqrt_nonneg b)
  have hq : y ≤ √y*√b := by
    simpa only [←sq,Real.sq_sqrt hy.le] using mul_le_mul_of_nonneg_left hu (sqrt_nonneg y)
  have he : (1 + √b*√y) * log (4*y) ≤ 2.6*y := by
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 1+√b*√y ≤ 1.44) hp) ?_
    by_cases hx : y ≤ 0.31
    · linarith [log_le_sub_one_of_pos (show 0 < 4*y by positivity)]
    · linarith [log55 hy (h₂.trans h₃)]
  have ht : 2.6*y ≤ √y*(1-b)*(√b+√y)/b := by
    rw [le_div_iff₀ hb]
    nlinarith only [mul_nonneg (show 0 ≤ 1-b by linarith) (sub_nonneg.mpr hq),
      mul_nonneg hy.le (show 0 ≤ 2-4.6*b by linarith),
      congrArg (fun t => t*(1-b)) (sq_sqrt hy.le)]
  have he' : (√b-√y)*((1+√b*√y)*log (4*y)) ≤
      (√b-√y)*(√y*(1-b)*(√b+√y)/b) :=
    mul_le_mul_of_nonneg_left (he.trans ht) (sub_nonneg.mpr hu)
  rw [show (√b-√y)*((1+√b*√y)*log (4*y)) =
      (√b*(1-y)-√y*(1-b))*log (4*y) by
        conv_rhs => lhs; rw [←sq_sqrt hy.le,←sq_sqrt hb.le]
        simp only [sqrt_sq (sqrt_nonneg _)]
        ring,
    show (√b-√y)*(√y*(1-b)*(√b+√y)/b) = √y*(1-b)*((b-y)/b) by
      conv_rhs => rhs; lhs; rw [←sq_sqrt hy.le,←sq_sqrt hb.le]
      ring] at he'
  have hx : (b-y)/b ≤ log (4*b) - log (4*y) := by
    have h := log_le_sub_one_of_pos (show 0 < y/b by positivity)
    rw [log_div hy.ne' hb.ne'] at h
    rw [log_mul (by norm_num) hb.ne',log_mul (by norm_num) hy.ne',sub_div,div_self hb.ne']
    linarith
  have h' := he'.trans (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (sqrt_nonneg _) (by linarith : 0 ≤ 1-b)))
  unfold rise
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
def amp (y : ℝ) := (1-y)/√y
lemma amp_anti (h : 0 < b) (h' : b ≤ y) (h'' : y ≤ 1) : amp y ≤ amp b :=
  div_le_div₀ (by linarith) (by linarith) (by positivity) (sqrt_le_sqrt h')
lemma hat_bound (hy : shape y ≠ 0) :
    (1-y) * shape y ≤ 0.8342 * rise y ∧
    (1-y) * shape y ≤ 0.8342 * (amp y * log (3/(4*y))) := by
  have hh := shape_support hy
  have hp : 0 < y := by linarith
  have ht : |log y - log xi| < a :=
    hat_pos_of_ne (fun he => hy (by simp [shape,he]))
  have he : (1-y) * shape y =
      scale/a * (amp y * (a - |log y-log xi|)) := by
    unfold shape amp hat
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one a_pos).mpr ht.le))]
    have := a_pos
    field_simp
  have hd : 0 ≤ amp y := div_nonneg (by linarith) (sqrt_nonneg _)
  have hm := (le_of_eq he).trans (mul_le_mul_of_nonneg_right ratio_le
    (mul_nonneg hd (sub_nonneg.mpr ht.le)))
  constructor
  · refine hm.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ hd) (by norm_num))
    rw [log_mul (by norm_num) hp.ne',log_xi]
    linarith [neg_le_abs (log y - (a - log 4))]
  · refine hm.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ hd) (by norm_num))
    rw [log_div (by norm_num) (by positivity),log_mul (by norm_num) hp.ne',log_xi]
    unfold a
    linarith [le_abs_self (log y - (log 3/2 - log 4))]
theorem left_price (hy : shape y ≠ 0) (hl : y ≤ b) (hu : b ≤ 0.43302)
    (ht : log (4*b) ≤ u) : (1-y) * shape y ≤ 0.8342 * (amp b*u) := by
  exact (hat_bound hy).1.trans (mul_le_mul_of_nonneg_left
    ((rise_le (shape_support hy).1 hl hu).trans (mul_le_mul_of_nonneg_left ht
      (div_nonneg (by linarith) (sqrt_nonneg _)))) (by norm_num))
theorem right_price (hy : shape y ≠ 0) (hl : b ≤ y) (hp : 0 < b)
    (ht : log (3/(4*b)) ≤ u) : (1-y) * shape y ≤ 0.8342 * (amp b*u) := by
  have hh := (shape_support hy).2
  have h₁ : log (3/(4*y)) ≤ u :=
    (log_le_log (by have := hp.trans_le hl; positivity)
      (div_le_div_of_nonneg_left (by norm_num) (by linarith : 0<4*b)
        (by linarith : 4*b ≤ 4*y))).trans ht
  have h₂ : 0 ≤ log (3/(4*y)) := log_nonneg
    ((one_le_div (by linarith : 0 < 4*y)).mpr (by linarith))
  exact (hat_bound hy).2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (amp_anti hp hl (by linarith)) h₁ h₂
      (div_nonneg (by linarith) (sqrt_nonneg _))) (by norm_num))
theorem cross_price (hy : shape y ≠ 0) :
    (1-y) * shape y ≤ 0.8342 * (amp 0.43301*0.55) := by
  rcases le_total y 0.43301 with h | h
  · exact left_price hy h (by norm_num) (log55 (by norm_num) (by norm_num))
  have he : log (3/(4*0.43301)) ≤ 0.55 := by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.55) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  exact right_price hy h (by norm_num) he
end SignedReflection.Reciprocal.Micro.Joint
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint
open Real ChenLoghat
variable {x : ℝ} {i j c w u k m n v : ℕ}
def expb (u : ℕ) := 120*S^5 + 120*u*S^4 + 60*u^2*S^3 + 20*u^3*S^2 + 5*u^4*S + u^5
set_option maxHeartbeats 1600000 in
lemma certified_log (hm : 0 < m) (hn : 0 < n) (h : m*120*S^5 ≤ n*expb u) :
    log ((m:ℝ)/n) ≤ (u:ℝ)/S := by
  apply (log_le_iff_le_exp (by positivity)).mpr
  have hs := S_pos
  apply le_trans _ (Real.sum_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ (u:ℝ)/S) 6)
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  unfold expb at h'
  push_cast at h'
  norm_num [Finset.sum_range_succ,Nat.factorial]
  field_simp
  linarith only [h']
def costOK (c u j w : ℕ) :=
  decide (((S-c)*8342*u*(22*S-j)*E)^2*S ≤ c*(S*10000*S*(22*S)*w)^2)
set_option maxHeartbeats 1600000 in
lemma costOK_le (hc : 0 < c) (hc' : c ≤ S) (hj : j ≤ 22*S) (h : costOK c u j w = true) :
    0.8342 * (amp ((c:ℝ)/S)*((u:ℝ)/S)) * (1-((j:ℝ)/S)/22) ≤ (w:ℝ)/E := by
  simp only [costOK,decide_eq_true_eq] at h
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast [Nat.cast_sub hc',Nat.cast_sub hj] at h'
  have hs := S_pos
  have he := E_pos
  apply le_of_sq_le_sq _ (by positivity)
  unfold amp
  simp only [mul_pow,div_pow,sq_sqrt (show (0:ℝ) ≤ (c:ℝ)/S by positivity)]
  field_simp
  apply le_of_mul_le_mul_right _ hs
  linarith only [h']
def shapeOK (i j k u w : ℕ) :=
  decide (4*i ≤ S ∨ 3*S ≤ 4*j) ||
  (decide (i ≤ 433010000 ∧ (4*i)*120*S^5 ≤ S*expb u) && costOK i u k w) ||
  (decide (433020000 ≤ j ∧ (3*S)*120*S^5 ≤ (4*j)*expb u) && costOK j u k w) ||
  costOK 433010000 550000000 k w
def priceOK (v w k : ℕ) :=
  shapeOK (S-flo k) (S-(flo (k-2)+1)) (flo k) (lane32 v k) (lane32 w k)
def kernel (x : ℝ) := shape (1-x) * (1-x/22)
lemma kernel_nn (x : ℝ) : 0 ≤ kernel x := by
  by_cases h : shape (1-x) = 0
  · simp [kernel,h]
  exact mul_nonneg (shape_nonneg _) (by linarith [(shape_support h).1])
set_option maxHeartbeats 1600000 in
lemma kernel_le (hi : i ≤ S) (hj : j ≤ S) (hu : 1-x ≤ (i:ℝ)/S)
    (hl : (j:ℝ)/S ≤ 1-x) (hk : (k:ℝ)/S ≤ x) (hw : shapeOK i j k u w = true) :
    x * kernel x ≤ (w:ℝ)/E := by
  have hs := S_pos
  have he := E_pos
  by_cases hx : shape (1-x) = 0
  · simp only [kernel,hx,zero_mul,mul_zero]
    positivity
  have hp := shape_support hx
  have hkp : k ≤ 22*S := by
    exact_mod_cast (show (k:ℝ) ≤ 22*S by
      rw [div_le_iff₀ hs] at hk
      nlinarith only [hp.1,hk,hs])
  have tc (c u : ℕ) (hc : 0 < c) (hc' : c ≤ S) (hw : costOK c u k w = true)
      (hb : x*shape (1-x) ≤ 0.8342 * (amp ((c:ℝ)/S)*((u:ℝ)/S))) :
      x * kernel x ≤ (w:ℝ)/E := by
    rw [kernel,←mul_assoc]
    exact (mul_le_mul_of_nonneg_left (by linarith : 1-x/22 ≤ 1-((k:ℝ)/S)/22)
      (mul_nonneg (by linarith : 0 ≤ x) (shape_nonneg _))).trans
        ((mul_le_mul_of_nonneg_right hb (by linarith)).trans (costOK_le hc hc' hkp hw))
  simp only [shapeOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hw
  rcases hw with (((h|h)|⟨⟨hi',h⟩,h'⟩)|⟨⟨hj',h⟩,h'⟩)|h
  · have hw : 4*(i:ℝ) ≤ S := by exact_mod_cast h
    rw [le_div_iff₀ hs] at hu
    nlinarith only [hp.1,hs,hw,hu]
  · have hw : 3*(S:ℝ) ≤ 4*j := by exact_mod_cast h
    rw [div_le_iff₀ hs] at hl
    nlinarith only [hp.2,hs,hw,hl]
  · have hi0 : 0 < i := by
      rw [le_div_iff₀ hs] at hu
      exact_mod_cast (show (0:ℝ) < i by nlinarith only [hp.1,hs,hu])
    have ht := certified_log (by positivity) (by decide) h
    push_cast at ht
    rw [mul_div_assoc] at ht
    refine tc i u hi0 hi h' ?_
    have hi₀ : (i:ℝ) ≤ 433010000 := by exact_mod_cast hi'
    simpa only [sub_sub_cancel] using
      left_price hx hu (by norm_num [S]; linarith) ht
  · have hj0 : 0 < j := by omega
    have ht := certified_log (by decide) (by positivity) h
    push_cast at ht
    rw [show (3*(S:ℝ))/(4*j) = 3/(4*((j:ℝ)/S)) by field_simp] at ht
    exact tc j u hj0 hj h' (by simpa only [sub_sub_cancel] using right_price hx hl (by positivity) ht)
  · refine tc 433010000 550000000 (by decide) (by decide) h ?_
    have hh := cross_price hx
    norm_num [S] at hh ⊢
    exact hh
def Verified (w v : ℕ) : Prop := ∀ k : Fin 128, priceOK v w k.val = true
set_option maxHeartbeats 1600000 in
theorem Verified.win (h : Verified w v) (hx : 0 < x)
    (hl : (i:ℝ)-j ≤ 64*log x) (hu : 64*log x ≤ (i:ℝ)+2-j) :
    x * kernel x ≤ (W w (j-i):ℝ)/E := by
  by_cases he : shape (1-x) = 0
  · have := E_pos
    simp only [kernel,he,zero_mul,mul_zero]
    positivity
  have hh := shape_support he
  have hij : i < j := by
    have := log_neg hx (by linarith)
    exact_mod_cast (show (i:ℝ) < j by linarith)
  have hm : j-i < 128 := by
    have hh' := Real.log_le_log (show (0:ℝ)<1/4 by norm_num) (show 1/4 ≤ x by linarith)
    rw [Real.log_div (by norm_num) (by norm_num),log_one,
      show (4:ℝ)=2^2 by norm_num,Real.log_pow] at hh'
    have h₁ : j < i+128 := by
      exact_mod_cast (show (j:ℝ)<(i:ℝ)+128 by
        push_cast at hh'
        linarith [Real.log_two_lt_d9])
    omega
  have hs := S_pos
  have ha : (flo (j-i):ℝ)/S ≤ x := by
    refine (flo_le (by omega : j-i<1024)).1.trans ?_
    rw [← le_log_iff_exp_le hx,Nat.cast_sub hij.le]
    linarith
  have hb : x ≤ (↑(flo (j-i-2)+1:ℕ):ℝ)/S := by
    refine le_trans ?_ (flo_le (by omega : j-i-2<1024)).2
    rw [← log_le_iff_le_exp hx]
    by_cases hsub : 2 ≤ j-i
    · rw [Nat.cast_sub hsub,Nat.cast_sub hij.le]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega : j-i ≤ 2),Nat.cast_zero]
      linarith [log_nonpos hx.le (by linarith : x ≤ 1)]
  have hl' : (flo (j-i):ℝ) ≤ S := (div_le_one hs).mp (ha.trans (by linarith))
  rw [W,cutoff,ite_eq_left hm]
  refine kernel_le (Nat.sub_le S _) (Nat.sub_le S _) ?_ ?_ ha (h ⟨_,hm⟩)
  · rw [Nat.cast_sub (by exact_mod_cast hl' : flo (j-i) ≤ S),sub_div,div_self hs.ne']
    linarith
  · by_cases hx' : flo (j-i-2)+1 ≤ S
    · rw [Nat.cast_sub hx',sub_div,div_self hs.ne']
      linarith
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hx'),Nat.cast_zero,zero_div]
    linarith
end SignedReflection.Reciprocal.Micro.Joint
end
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Sharp
open Real ChenLoghat SpectralChen.Intervals.Rows.Ordered
variable {x : ℝ} {i j c w u k v C : ℕ}
def denom (C : ℕ) := 12*C*S^4
lemma ratio (hC : 22 ≤ C) (j : ℕ) :
    1-Cell.correction ((j:ℝ)/S)/C ≤ (↑(denom C-factor j:ℕ):ℝ)/denom C := by
  have hs := S_pos
  have hc : 0 < C := by omega
  have hd : 0 < denom C := by
    unfold denom
    have : 0 < S := by decide
    positivity
  have he : 1-Cell.correction ((j:ℝ)/S)/C = ((denom C:ℝ)-factor j)/denom C := by
    unfold Cell.correction denom factor
    push_cast
    field_simp
    ring
  rw [he]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases hj : factor j ≤ denom C
  · rw [Nat.cast_sub hj]
  exact (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge hj)).trans (Nat.cast_nonneg _)
lemma corr_nonneg (hC : 22 ≤ C) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ 1-Cell.correction x/C := by
  have h : (22:ℝ) ≤ C := by exact_mod_cast hC
  apply sub_nonneg.mpr
  apply (div_le_one (by linarith : (0:ℝ) < C)).mpr
  refine (correction_mono hx hu).trans ?_
  norm_num [Cell.correction]
  linarith
def costOK (C c u j w : ℕ) :=
  decide (((S-c)*8342*u*(denom C-factor j)*E)^2*S ≤ c*(S*10000*S*denom C*w)^2)
set_option maxHeartbeats 1600000 in
lemma costOK_le (hC : 22 ≤ C) (hc : 0 < c) (hc' : c ≤ S) (h : costOK C c u j w = true) :
    0.8342 * (amp ((c:ℝ)/S)*((u:ℝ)/S)) * (1-Cell.correction ((j:ℝ)/S)/C) ≤ (w:ℝ)/E := by
  have hs := S_pos
  refine le_trans (mul_le_mul_of_nonneg_left (ratio hC j) ?_) ?_
  · exact mul_nonneg (by norm_num) (mul_nonneg
      (div_nonneg (sub_nonneg.mpr ((div_le_one hs).mpr (by exact_mod_cast hc')))
        (sqrt_nonneg _)) (by positivity))
  have hd : 0 < denom C := by
    have : 0 < C := by omega
    have : 0 < S := by decide
    unfold denom
    positivity
  simp only [costOK,decide_eq_true_eq] at h
  have h' := (Nat.cast_le (α:=ℝ)).mpr h
  push_cast [Nat.cast_sub hc'] at h'
  have he := E_pos
  apply le_of_sq_le_sq _ (by positivity)
  unfold amp
  simp only [mul_pow,div_pow,sq_sqrt (show (0:ℝ) ≤ (c:ℝ)/S by positivity)]
  field_simp
  apply le_of_mul_le_mul_right _ hs
  linarith only [h']
def shapeOK (C i j k u w : ℕ) :=
  decide (4*i ≤ S ∨ 3*S ≤ 4*j) ||
  (decide (i ≤ 433010000 ∧ (4*i)*120*S^5 ≤ S*expb u) && costOK C i u k w) ||
  (decide (433020000 ≤ j ∧ (3*S)*120*S^5 ≤ (4*j)*expb u) && costOK C j u k w) ||
  costOK C 433010000 550000000 k w
def priceOK (C v w k : ℕ) :=
  shapeOK C (S-flo k) (S-(flo (k-2)+1)) (flo k) (lane32 v k) (lane32 w k)
def kernel (C : ℕ) (x : ℝ) := shape (1-x) * (1-Cell.correction x/C)
lemma kernel_nn (hC : 22 ≤ C) (x : ℝ) : 0 ≤ kernel C x := by
  by_cases h : shape (1-x) = 0
  · simp [kernel,h]
  have hx := shape_support h
  exact mul_nonneg (shape_nonneg _) (corr_nonneg hC (by linarith) (by linarith))
set_option maxHeartbeats 1600000 in
lemma kernel_le (hC : 22 ≤ C) (hi : i ≤ S) (hj : j ≤ S) (hu : 1-x ≤ (i:ℝ)/S)
    (hl : (j:ℝ)/S ≤ 1-x) (hk : (k:ℝ)/S ≤ x) (hw : shapeOK C i j k u w = true) :
    x * kernel C x ≤ (w:ℝ)/E := by
  have hs := S_pos
  have he := E_pos
  by_cases hx : shape (1-x) = 0
  · simp only [kernel,hx,zero_mul,mul_zero]
    positivity
  have hp := shape_support hx
  have hkp := correction_mono (show (0:ℝ) ≤ (k:ℝ)/S by positivity) hk
  have hcv := corr_nonneg hC (show (0:ℝ) ≤ (k:ℝ)/S by positivity) (by linarith)
  have tc (c u : ℕ) (hc : 0 < c) (hc' : c ≤ S) (hw : costOK C c u k w = true)
      (hb : x*shape (1-x) ≤ 0.8342 * (amp ((c:ℝ)/S)*((u:ℝ)/S))) :
      x * kernel C x ≤ (w:ℝ)/E := by
    rw [kernel,←mul_assoc]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right hkp (Nat.cast_nonneg C)) 1)
      (mul_nonneg (by linarith : 0 ≤ x) (shape_nonneg _))).trans
        ((mul_le_mul_of_nonneg_right hb hcv).trans (costOK_le hC hc hc' hw))
  simp only [shapeOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hw
  rcases hw with (((h|h)|⟨⟨hi',h⟩,h'⟩)|⟨⟨hj',h⟩,h'⟩)|h
  · have hw : 4*(i:ℝ) ≤ S := by exact_mod_cast h
    rw [le_div_iff₀ hs] at hu
    nlinarith only [hp.1,hs,hw,hu]
  · have hw : 3*(S:ℝ) ≤ 4*j := by exact_mod_cast h
    rw [div_le_iff₀ hs] at hl
    nlinarith only [hp.2,hs,hw,hl]
  · have hi0 : 0 < i := by
      rw [le_div_iff₀ hs] at hu
      exact_mod_cast (show (0:ℝ) < i by nlinarith only [hp.1,hs,hu])
    have ht := certified_log (by positivity) (by decide) h
    push_cast at ht
    rw [mul_div_assoc] at ht
    refine tc i u hi0 hi h' ?_
    have hi₀ : (i:ℝ) ≤ 433010000 := by exact_mod_cast hi'
    simpa only [sub_sub_cancel] using
      left_price hx hu (by norm_num [S]; linarith) ht
  · have hj0 : 0 < j := by omega
    have ht := certified_log (by decide) (by positivity) h
    push_cast at ht
    rw [show (3*(S:ℝ))/(4*j) = 3/(4*((j:ℝ)/S)) by field_simp] at ht
    exact tc j u hj0 hj h' (by simpa only [sub_sub_cancel] using right_price hx hl (by positivity) ht)
  · refine tc 433010000 550000000 (by decide) (by decide) h ?_
    have hh := cross_price hx
    norm_num [S] at hh ⊢
    exact hh
def Verified (C w v : ℕ) : Prop := 22 ≤ C ∧ ∀ k : Fin 128, priceOK C v w k.val = true
set_option maxHeartbeats 1600000 in
theorem Verified.win (h : Verified C w v) (hx : 0 < x)
    (hl : (i:ℝ)-j ≤ 64*log x) (hu : 64*log x ≤ (i:ℝ)+2-j) :
    x * kernel C x ≤ (W w (j-i):ℝ)/E := by
  by_cases he : shape (1-x) = 0
  · have := E_pos
    simp only [kernel,he,zero_mul,mul_zero]
    positivity
  have hh := shape_support he
  have hij : i < j := by
    have := log_neg hx (by linarith)
    exact_mod_cast (show (i:ℝ) < j by linarith)
  have hm : j-i < 128 := by
    have hh' := Real.log_le_log (show (0:ℝ)<1/4 by norm_num) (show 1/4 ≤ x by linarith)
    rw [Real.log_div (by norm_num) (by norm_num),log_one,
      show (4:ℝ)=2^2 by norm_num,Real.log_pow] at hh'
    have h₁ : j < i+128 := by
      exact_mod_cast (show (j:ℝ)<(i:ℝ)+128 by
        push_cast at hh'
        linarith [Real.log_two_lt_d9])
    omega
  have hs := S_pos
  have ha : (flo (j-i):ℝ)/S ≤ x := by
    refine (flo_le (by omega : j-i<1024)).1.trans ?_
    rw [← le_log_iff_exp_le hx,Nat.cast_sub hij.le]
    linarith
  have hb : x ≤ (↑(flo (j-i-2)+1:ℕ):ℝ)/S := by
    refine le_trans ?_ (flo_le (by omega : j-i-2<1024)).2
    rw [← log_le_iff_le_exp hx]
    by_cases hsub : 2 ≤ j-i
    · rw [Nat.cast_sub hsub,Nat.cast_sub hij.le]
      push_cast
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega : j-i ≤ 2),Nat.cast_zero]
      linarith [log_nonpos hx.le (by linarith : x ≤ 1)]
  have hl' : (flo (j-i):ℝ) ≤ S := (div_le_one hs).mp (ha.trans (by linarith))
  rw [W,cutoff,ite_eq_left hm]
  refine kernel_le h.1 (Nat.sub_le S _) (Nat.sub_le S _) ?_ ?_ ha (h.2 ⟨_,hm⟩)
  · rw [Nat.cast_sub (by exact_mod_cast hl' : flo (j-i) ≤ S),sub_div,div_self hs.ne']
    linarith
  · by_cases hx' : flo (j-i-2)+1 ≤ S
    · rw [Nat.cast_sub hx',sub_div,div_self hs.ne']
      linarith
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hx'),Nat.cast_zero,zero_div]
    linarith
end SignedReflection.Reciprocal.Micro.Joint.Sharp
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Fold
def hi79 : ℕ := 0x21ba20d05203c1432d0948862000805412004c408a28103840c0230900120806711282f1000c0a0923104628c495110c6006e002208885d68a9510011c21cf42aa44a300913084c20838114d65281ec30c8dcc01000321b18020d148625c13704a868c10a10222800cb08a03e42410882614cd8b013259018018800426091c42042804c80405820a2009a02418a5e4433000445090c2910188604421256a20c1288511a3088086464423c8d0090ec011500f5128ce813901210570302291267008c93c13282408b0410247868042406050d01350121053002a018340191241944896b800092801d502562ea051c2820605542880360c9409624e1042bc2425815c1081082220444d8a920118041010e50a2a3989003408009500705584ed2882c20a864020501160342a31429ac980d2210022a8512802846800ca065482f0ea03051eab1001c8544a0401100198081301f46600784a847044190101c70c2441510853345002d22d0424010706301a818828004984e5f0048466c048401023073808010624d4448a90400e60810701a0b18a0a1c2022504419750832c018a84a2b018212a08201048a910d401c381033042c9e32901d2048202b21285005f8e4106ea12006874c09c242100807a0c21251b4020429511ec800c010509a189842c005c8218b1aa18010082821254b0448340068430092086508a40313e00000c2d9810027185b0da20480804a0c1003c034b0c242400110cd040884f40104b4894a2124088a851011c022b2100a245f60406b9000541612a068030808440a01ce060a200101203003843092ac0f822a246800d401a2c455400a9200c4a0aa0b80680a060b095dc1387c209530c00002c22803c0d0a88002441520c2006a602308429a4010c01a10080802049004560011261082c44e200030418588144103358d3040c0e00c998046e204019122c8460f6820410d514e84b486a204008a000b59109b846a048a2b317000a1483001021c96411021c04d0a25638001832a8d5204bd2430028832914046040080508c3020085f3228500d5419b4012cc4140a4e65814c15a66280230c500442ea21a92a12c069862001052689140762e0844062606604659880116c619c910040a1441118d3c8790630000a202c850381004f4331204389c50e88e684089c202c0c43498214c0d00494928002a0154e09c00c888101a3212800a1083648804c3a1a600804c53400381111a1d2280c001e0e04828601481a0104109334832c640240711c8a9952022104c902980c0c0801122442828800028f202025123900e24092d1341f00a99681a40290484b525de3a88a24140027100006000600428a93507244c82033801d2e8c91e40a84e861100c78e20072022689898808244c75223042c816a040002c7108024020c200902d0205148802829c0291114a5420015c8785a22cd4506a018d4c8c11569201c80b2210c2d4949c1230b0062885234340200181ee6085b08e14cc404104216c12482bf44400f0e7298146200d0a50384690288494000d491059472084172623a04444a02433071c90b43034184929480424800604003ae3010399100e10418b00409404030a286544822b0280c8d0d25e66a8808c1d22003013f08944011056b120142a10704034018841036022204e48c00203890d8040944c86003c4a0a142382401860008a134803617921824052408b46458e48a18504121243105043c020a820c688a1477120410a8ca3211344090860140086940e2883160855aac02623405f04108c82d80301100090690824d29453108d2d08244f084438be04182162409c0101a1e0580a29432c0ca10a338160001000b23881e0d2012030b8094b9561289142104480281609d1010908688e44ac645129334405450829921803800980540d082020b01401cd50c83a4170909d038a0201602c03846950b4b4e0408c39021ae08872203040a0c580ec32021967189042010d189020684000a240840618308427098023964400b2cb400d560d29340582221202c3941080502510d45608100190108bd0b1230204c852a14d0b0001c93275800d04d86b28e154a308108a16945004142e8d88320140800832906086087185505a891310402223358998b1247208400c46c6043006330033068068182c00a484f4201c890940234839150102f2604b08345a018d1482511aa000a15602a584a51834a83d4082114445a58502639206082bc21c486076307090024013e35803c8602404004c004006380071c598441698025802424511590102608a01809f108a6045204018091412041a80812080d72490d0c34c260615a101972c3858c0cb48428983112490ea868057182b91580e00c6a44198ed344250bd1c003804c100340205912199e0040814606201600c82995262b9050a80028501442821340512e0080a88e05131817c818c0021660a8494a09008290c030628a0041c3a40326905200a0e65605aa695027440191c30662da83d938011c880761a0911c004425a230d480265c480aa00e702fa1270c61088a9208800144f080058112d400601e0d83140512a210608c68a300073812020272a4040288314a043c26800a48801a1550a4010902a2408110d8283442589494b2000100e92414a825c42da0b03d05d03048438c4cb80082904469406a45c9291196d0d0c80285550019088802c22c43705424a494e70830904251aa20652825600086883a908a0b44c7903b1490ca00c20a326503000913478e80d4899451018ccca80214070d887460a1110a8814c41286129e484120d41ab1465884a3732c2c60ac82410c1a1dc1061820fd241900aad0140270112c5482138668878c11186aa89d68088054359c00e70903a08304300a6549ba9c3c2a001992324246c2c0111208d82d9e00983141103f548538a4b4c1182040a8db04404522390146819e20c0560f30c4a5e308440c20cb0c481d4ca0d4b2c01a392d4a4059111e033a62035088002404c21b007cc0d2a033628425dd280100714611f20086e4848d56820343826e0b8a60c512830c2882085a280005e0805106184482c01c2c291287c0542491391445e960441150425450809b302d218b2a10800d449207536ca50080a0301c89b9801a6460688764a2499558820b4528ac823412810b42b277895401148440bc0768200d8e01413644588b1090b0700160311d81a6801249122022609e04764e1b0001f208c2cc05a124a6810bb359568c3c502e212c520ec26c6aa4500a3e2102bc8090491608880798421420dc0124392c6423986286888741aa0d49300da350d81dc6b83010c0b87998854c43c1d303400140909131124d1372ca420cd8f592530a1c94a2ba090315072cd7a4e60360dc606808f81ad6881b81312f0c46e45102f3b01b8cd1505d0a40e42d254ae30bdad44980cc00
def hi82 : ℕ := 0x1c0048930f0b4c816a90270214033a2016252160b2874054099956404b211085706c805a2240380258009211a42807c209000128040ce2b42998a8094180080020126a8090082c0881014416029492082362160250ac28c21082410b846342248009c5aa014a5066502829449992189c85c274538f092418b0501ecd4203182c89090452d4c05003d01bc0c120284100549131c03045702b92057088c0aa5451261045120584138002804c0024520844c0ad5148016280902182259011c8c0a04502019b1016220c80f0c1090021900006602d01831d09684102070010500c52a71307b4860e804829d043f44904482324c00a324091960242c45182b3800748310e1808083e37431006000ae4542329610a10dca10609b4440519042a900af008212b100c710b021160165a8a8171c08078804396510200540888c14c21701423c35aa868084c01000610680b62c820c2d991a45106d093000240a12cdb02012275047103204864841e312a120811712501254a08905c080a80240bc49da7001088425621030b8020c49901088407b20a0806c0a084202201c9a0015209a8220782d20642800c38609d5288605420c130800765844a05648a5a00c88063a108d8140350344202416022a4011be0a0870450800d05100284e40011582188020b48042004824e858192640159a00846c083111021048340590151800e08a080022604d602162008d9180808a06129bcf1024800c244490c59012a8250244c421348c19092384066b80d414263401087128028524808701704102188314886d2322921400caa2b0128a2081814130031600440a8281040d8044030099690a6640950c00a0614a824243a104882c84082a5048636d2881581646088310804029e2806e802416080e019125ad508d0044a82cc8b21d01c188301b81007e90a8c010684418240524450b091a19440800a0600e599580a50a08d0821a92522582700f2b4b1d480401de1243aaa21c4060603770020cc080144a281518005302c38503c25a8095040082e8d00011a3428088061d911402404801222604280c350c011881c0104421138c40c8240229a80405d06c82a1d43000e06c1200614a2846880f45886770261db00024e4444a414224843406a02194c49320a811094003a0501a99480a3902c2c44c88a000641099f4270d196019440424c10900498960341db120081e92830208a11020504ad11940882c42f53410850e0e040307190085808405ac040a181458e440c20010a821054048016130a414a4104500905119019d01919406864a23a00ccc2c0000274812c018e3428005001987925101c88546a000fc2821066e1150120703082105c100ac026315204880ca2cb106850d68c8240114b9041590e65610394486c0481b42580384a1461000dc35a102520b5290424be22508a0d4040b14a869010a00a409112022828b006284114cb260000510b2c8422089901b002c44db20ec61013c1d8310100642920d280034cd0c10a011843ada0306017120005a408112803c0c4462205440ac817283618ac4101446a0454c0a162e01088400b072f31b482d0288210a8415248206418030ae081e041380400449652825c015832044088313900540a02015240acc42738348a2640300119412802070000a515035439827085827212dd0e0930016200809e4460050418202948e0c11240f8908020812208b17027866440c0c06a22c0981021816cdc05108d080a8184020394254b48656b0ad5141000248414d10851259160913482828930193623090b2905d004c921e200c0008420601a191092a100283139a160204e00688f1207309c8c046c04c650906104705602c008608d214342420cd30a02147801a000062f14380800188157c23c00650898348030461212d0468908a883e102419803cc504261b304d186ac4041541c22ec211100e851490a030a0645421a0108988c01057a40480590b414d292002136229144186758224401570b044846a00400811b72152642a56001000c5c80790100410033b04000284c50013b8320098465362444a80c29c18400a000402581082521a145422984081206403d188581871dd1800c0648624c2838ce00624660000b0e4502b8b2980188a05f9809030c3903ab04640e8001490a8a409a0041240d889003502288c814860001950844440738008033903883d09400c1014880349a7005c00d048010099020406843094c7420957d20a12ccd510163040ca0421084a04d9221172441c5842ac140060a4190604c353017541aa044780925c2800a0d20dcc09058476e0bec0104061cf200839459a134961501ec165152b20204a120230110614a8a340107807002d584118141403b0008e2856626879a000c6ece70441ad2de5c1e52021e489009080642060860a202aa08349e22204c0120825a800141143082c959130a388e6c3d077410040629035089684122020400121812494120800c101a6a5050140c03003b10b18a0988c1805427c09529002e600c000a20e29d392504664e0880c803c835661c91b04f46ca202a614188b1510696190a203e28501110221a72033a202c411c120202de9480021001c9e1c10a152024483ae9264621258682802200805b0ac87100134422a511300a0806c00294818c918242c12729a596104286840c7188422914da0291725203192b400dc4e21001c2418013b6452c586e2c4004a945d1e24081a0850824a694410100570405a420b788088590522009d44c1380c8938de82e0304816c8d7280e640105039a95055a075066452023431004ca80372b8429220ce01030dd130210c00416a102c2815471a0172008a72d14944888293210610830b30082a011b90d7000482194d0c24315b0806007450e2134081c8c22272504a06e8904c810886a0212ee10f126c1946d0068086c4c04a12285324212086209c078028380062050ab5f118331c4300722d0008910200620383241300244c09c4409e168206194c2809245150201fd0b422082c10b806ea411a095250c000652d046cc70b280a16480c2706058608ca011565627510300310149199e66c8215682244a450c10a2b3986609236a0b09452691074a850df04234083c9c1e00a61940b98304081488bf6026ea4420234485905d023398890aa01827a9c0410c2000bc1768510f0e0d5028860422422b9014c20c5526c03a8a1211412887a4f8887108fa82414c10034088a1e040550708d2004cb094a13654acca120848a181d42b6220138053003a4b318994d260c15601f81e055462188000be95e05524a8ed078a40f06d017a69230b88b506824645c202d9028a41810ca44c6f4438e10703205c33f6b0a191c9867029185b3067c6a006e93409c261f8ae54925c41b9bb48c2e9230570361a828073148f785a85b174914d418a6704c93f2d3400
def hi83 : ℕ := 0x142d819208100800903026ad26048344a04249434b80855420a2081a81a203190f0420ba416091588ae253096004914034029681f4010409161244502291300c00e1012793036043044878610124301a800c238a015508c000819114fe4e0108934a0b104c042716c01b00257c02614a982150880088a9412468b03894420d0202a4000580c82240140d42c141408c1dea248420439610c60004508b29318ca011d16a08a011d104248064478810012018aa0140ac00500280006ca0510a1234424a302916401c3080028066d5b198282005ec02317a24004216644000b084c24808cb4080020044370910c628141028288f204c000498144b00794660a10a369510c41800f00b4a0900080348980409862941e8000c807810047a057c024002a21766010148a81885950425010e58460a1b00cc3017b12080a4c82802112650602851020d0010c51f268182000638a149814c6663885a01200e0000f041118034008e2130c09a8278142130a088427c290b98000c2024b621a430c3ce33605808000105e68454130be104c8144a029142700aa84400c05180091022809100086c65880c3110920b0002c4280f60358ae24e304691020b23281d25d20041010ba01e6840418024081483d225180bc00081549a880c60072048d10481160ad30018840a81a55d0a93c0008c223f0600d840300440d0090a10036804680167c4615b89d41026301215c10820c23aa805817018201082c098e83524210800a88480108d501220a974d12c01481e00d0ad0d2141611162141014e020422a00058971426814d0225204113200f44c0808984845c851310102f0818f8009000290929640c2a885a1002a0e81541606286500b00c4b69000390e2080e888270012c50003673900a40e05664c8a41c19020832415888060105609220160103112842088c0724252648006a404408211580b1b25311007002645500880392f3800801244c8de103e20001c05204480139a880050230045850438261009ca12c010031350120c0021512c42c8bd050608240b818a44cbdc02180200f1189004244820028695809543c2834400290105f0c014801034160c89aa001500439110a809c04094000788e6142826024081a0a521145086795940890800036490248452c9400ca0010b40800156001c030464641873809a5012232884044e9d1602180000802244a4c00ec326210b18c4640890a6015130a88022ca570670a80000108dc18022480b0440ae52a01d00b991058541d020834090043838008e0c8930015a1086fb710d28e021a0c61cc846028012c3080430246820144868482ce804ab01649843804a4008811c0901ce164c51221120811c8490c6049918cc6808b002104188ea82316007c428e21c204a16085866058e101135a12222801ade08c814c3ac312606040198654b001020e280305808105800850192a6647114e0a04065181806111061009a0410aac5372d02d0001082846000c01708d028034b10ce10a10cb41c05406918118719a040061516e089c0093c00a2096290f65c10484aa30322607508c03c370019110204a06130c00262d1a00f32a10d082d000892d2000e714309d4b081080c8a6b49246600142130944018110848c8144630e0a82508a20a14811451b0c1c2880c103a0401504990843201801133780604670c2048829c40676e0bb4852b031c315a10140403a0920060004e0032801820a002251154020953112b45802603007c3004f02a04432888028240c60281b41841e54b08d316301b23950a04484d8340e04801002420c510a89205c44582110048a091501e3010a346410a0e81346022d22e4141a9c00249000c2021300a890043020b58b8b885801315201034424c840720861852c224278401c121d2224a8940001967e5030081ac6c069012432244010a00cc31888a6d210c100a28275a8e909006482d7060184060450c2b0010c49d250292c2520160182a0d4168ac1308a488080a61832470974010298320002044a400a11462459d02c30b45082000a284458102b95a2025ce20a1903009494843c9418b1140d00147c0147c208c8504221092142b00240c9081870224594658c212016133180648800840674186a8b1b8864026042939308e18320944a008d822c41000782f1806a6110189017084800129b500f607825e04288d8c182060531660222461908d1205161e001ac4200990fd299040e61802e009c5141880d5261c16835b062038480814648880a85249062d02185060e80708100d09c0383c0114864072e1018001890471080a8d80b444420c8a8164489450c25c52c40044800304148ceb1421421c60243698294823a8500ec0498920b2a0d5116524c120112a120c8048204032ad91042d4542139a4a0e00a3900d026602684a7115408a709504c022a00143405e001079a6708880da82084128d00d0ac090b10c2069010a24b1a4041e0cd21a224820045318b274144ac340508034a98a402a00018a020940698619410a571cd846154a85b132830cc80d003009685d20bc801204914025236240ca18d42a201803600084a44120a100d214f0b2030449028a041805492854444891ed94a21068414b031880410da0050e008258112240440811859851810a011422a147a072403788102b2c6840d221c120fa5322a47164e8c00083b40a060a030504006b0e751440c959504501f08131200ac344118119265c260a04a812c19a3a00a4547010c64089d09165250a11d112b6a0d25529800de08c00b2f3182807011130818026a7204a605cfa486148209d2486ee438903000a81813506014402023a2a0440cc62a630204d05e8902f82305c1c44c211046085226925b12080cc6643c820680fc1e8371202584a90c04683115285911ad20400262282890a912104e81e129c1e2059948c0210d0ca3310280000fe1070901485222f2066585200b020224b09041bacec01a1c5d4920cb2f201ed00e81a606a041918b1010120a0308240755880d0062131a88aa12c0995025b5104d8348245144892401b798334801080b4e492a82a222b55131806442e4742260828a43a08e2680608ab441801e182014568000858e831a641bc20e7869806d847024a286481847c2a06c20770cc15240821aa389979e46446912d17804c81cc8ac007c06132385542b6cc315928210c692205406b4248dd00c6ad692e05201593b88a7641111212341ea4915049468c88c8a422260416e36864098c00ba015299044180012574123916b0f09478810804a1451050ea8fc6a0416f8cbcf40b86709999021009401d070cf0a8e14b283602264097b7834c410ed002494c548c8cd4041a5189ca566bc1a093921242cd2ba8156e5104a324d42e0d808329a13c2c09500acd54c823334d3468b8a3fc195900c9726cc12c3a249ecf172bb227c4800
def hi86 : ℕ := 0x302a0912528a0b0318109c00820441c3844ae454143622183903116150804d3c25852036c1b040002c098900024405421101008084391000903a486331088120472903d0809c401606a784602220dc435123900640108020e190a4c3087a250880d8000000110a40104620394d287310c09531066a41058820c4460c808a30400f000e0882be96143804112aa0610f40483849808a00a1a507a015a409404209402e018612a100e006d82242480d0a01f122028832872021b9d11b2096649d009d1e0d1812004140024472a008203c85220540114e08400081216826059041d16810288150122494140e8318b0400020a00090809513408c108849419e9050c310b0426a896061a8121642c60002046021063553860c0c01013e0ac0c0841000a88bd2b03c62451801b1809148904f02c42032009508f2869344580009841706b480102262492610ad0b200a16818b40650400048920c8685202c0206034040506287250aac0226185188820240a82628d520161818c5054c80828c22a06c02d940422680c40ba0a2108008a1242120080db01ca20a12205424a00c28840a4016d04c0dc864ad0844203c408a366522058439864c2980201510aba1a80d0442ea92384312c1600c30600409010841124205c4a47052908d009608221102049044ec80b0210000a46c04016045dc28340704602e801052404500822d8461a0310140a04688c40560a9051000c05004181260821c04b144c61914802b362289000810d64280a0a9058189772122102452430c14080c01ae3220aa5002440608a9b03002021b88480412465010a81404a8c860114c097c00a10620a101e1d908810c050a04601d1488e3020c30db08408c0280502171408cb81b1320c800abc049a9580e28501e21950208480418040570208446329b0602713412852808c8c314098615501e029001089b6e524cc86105f480228101604d64096810c3902e09401000c0284805204a9449620200c3302983a118394131044c08146a060428099842100144e06205211298cc4380248149422ad3006c92d908008e0179218192a8151020182200020b101c580088455989c080882602805650a60d24108c31724e880311cb48a29070b0901084426252218a084e02212c0cc18389644068080b1438d282114816e00024224018f0d4626c1541008b9015600752601521448080b4a18438082ac01ac0252c030040221911a0304010e102858a584308060402b840b440e248002097454845881a9018fa91210f2021e54800b3008394c214708888000473580203085c20e48088855222f041426002c800120b8538100280040005d81a2644863ad1a028020b880885869c004623b938248048ab42900004132b0cc4d0802134d08d5420b803a738e1900108244160c814200580020060680d61c31a065006200008801182134303b480844100491a0024680e217132401a2cd49818116188550061b2491081141d8a200ba160441a039b0421a1b0950104046208a233094a25013890201244b000400608629604541a0d0a83120251de9450aa670220e40ea8883503348692cb80413d0441090f30282c0dc024604214208220b018008210600cc05a06c580644153a06002bc80361210b98842212760e4459894a4008c90754600250010122a0251d18054080ca60243161780509451ac708009113e808300e4430069a6a810c40d0321c95a0878802027445202b10d40e508dc0592320140d10a102e41a400a4984001009010e3852002a2040406030d20889c081e20d02000704a024a014404a68c129888932024d10114a58acd41088824495ce22111164d0221c44ee200460207001402312106c6086b09051414c3b83a4c028c1201200c47c4128548229c92a00600120649e800c3a51188648840482a8c5de020908b20405280120348a509ee3191468519804a200981918180da31152084484871012180064e4e11f20a2900412e743a4e4a9096112e00059040003b11d14a5c28142d0c80c8e8c4027326c3004db0403ab90cc928218ac08408949281822004226c44412006041e4402906423299e0802904498110020011dfa0314428108c3b4058404281c0782495a33691e0015a28484f85c02480518a0441c88e6003009184c0149f8221004c2124188f008044069236140580010080429848a0033a028058a13102c085092445a5888d8896280016499b19ea48b429847054027049002819e613608835c029a51a213178965040d0c01b453304604c0b4480168e31030c2060a0022342a51a508163cb8598b08750248a285b0404906a10204cec8541d13b8890d094400a458a08460003e1463c03302503082a610071288504dc0f82d3086004a079282268029603050ea2c19da0e2724a0d82621464110081b444120ca1e7512a78600920d40800000012090c80a560dc0908b0406a60513001b2e05090a38c438380063905c63200122a188dc0492811a26c03f094644c9cc102a2ae018b238e24e0d0101f71ea0e0133092209884e02468c0050c36300aa40dc0830200389c9310d00050a3205801614a02160c28c671ac0681fc020c1440800600e0642c202080451017900bca228990a805d18600105049690cc43020811a30030bec496155189025c22a02682424a11580020232d006c016012040533a500480dc19020a2de1b4000060d29e018e1e25282109b086a101f2311044647004827890003a046acd44800903c6901d08ed2746202205d012418820e86264b9491244d20ec88060132889240321205114808873841d04a0058a17489213544340390854b0ad08418b2c878447a482062118c10d1829110b2234541400a803024e01e03c538080c3003b1d8608d003a004cf52c1717428196b01123ca0c980cc65012880a001286a072804508220400ca29806c64a7c114a408212530e06140bed0449208919000460522201374a2d3f0a508604d490da00a111e08a2052d215b8cc67019125272184791b12802440d1850810f28f5602314b0ff4820412a834c6289e4200e548b065322d085038464e35c28304dc110110254188204d2180a6094a13b34a07a0648d1604d09bd11242a2a43091a5e20848432044ae704039119850493940010c14ba2ef254241001e4030628190470268550898d3781087030b056840e725009a16544824210810c2a3420a2904c9a042031c8d80828a6e1d193452481d058622f0b8c3a0205a44591e8e14c602c1484a530841c310504aa3471251386380068bc386c8112165384038e73615207c8af2a04483b94123209a6c1b31170020f5901de00c26594bdb4484340a802584044c8a9c6461641d2216c43002285042af31c01cc32293819b9a2409843403821c49946914612d0c1106626cd8ccd81e3e007da635438a8b5071fc09e024c6b225dc4fcf921000
def hi88 : ℕ := 0x3121a046c6315038c1586020561221f8860f612862898042301042851448280402102c890220d480835c6020241211441052c033480481dcc99e20223405503e4223818d80a0e41101c34d3c20c085806036889a008140c284800303000c08c905180210820045209e12695140441c2011014448928a0505628c80024310085838552804008b04043003c0520a01c57480b0e4204006084918a40001b48270a344081c2bc50142160052044881807b00e80009220610109a2c25880c4f18041a3a4051b20820100aa201b0034482c0608da9102c06845092120504a40147017442220220480988488422803605420b0b4de040d226110000972869638150401504101013da2e092180f83260a286c20164048280482a07102b5240a0210499338090482a11d05b420835020eb024e5092a03224840942690000984c0cc480c49298254d2028c03511000ad3c002108285001c508018da1b10000909c620a02051cc000014e788102853243014113701ca9531082284168241204b4a054611c0002b148840400c0838806610741011803a4851072002027010d00e01245182be01580280d286226904c8b640a03d89010042ace00d01b1420f4c00304c854ced01061a25042013320ab50900e42073052121094c24c20543424a01c1984888881e3a0170005222067420896c2c220020c819ca0000c1a82441049e1260210080210720009c9200882a3a45544a1451428050232b0903a19e0600cce29699a82805403280129e84c4024822095080a2574025d4109920800c7902052c2a8241422448500c80050028011b8a5a410c0612430e308b88e501010005184404c406a04840c80018069300031003a0142740b03030b08254a1560a0105e48fe152200682042060c18890d4c2c10138ac09c219428e24c0134290540806800a8a807e0e00408907269000950208a0d5129430e45429aa2510501821211c600d4a0e230a8ac0700405c400819105a238d203000085e4442380c2e70a022871012892b04000950048a70422710c8a1700cc1ca907052801000c102c8c816b101165497c0e3074881a308240850c55008010980940602b0214a510032c670551c01268497428003842cd00111081c116b4076814dd480e680050001bd2c40008892427e0c02900828ac04090121309094d226548c88010f05408a81c1004680242099b02a1f022ad300e23cc00e1054608c901c41639c0229132401503300326269548684141043200050cd015080a2025408a03a0c0d60859444001800884105c1895d3f004600198308004600c220a4a2019c49d1320c044a170030840040a4314218dc0434404595290c298801008e0070f0532a080840018205400ac282b0411107918182a0384258d93a708400018c00e000114b9c400404740611443883821b220940169121bc0204c0a428610940829008421620006e690110b201469214d283016538462b4212c50570413000a0b18d8068409a810820ee00d50251a4250913024308803224d2180184031606084d10229484858229d003e848a019501a60400a12204a00a21ba3004296011244007016213620020c8bc0136450090cc5e84b13110818680000049110518911507944851811c5b024d15ac10724b11a948018d2982a010b81501303644244875030318438ca0231408c8808050323003012a4000052588c7c4604b0083100e45159c0418800083114148c84a0150cc30890842000bc12f0a7252020b82c14d02b028226480600c13041c20dc408d30c002824806678b11080a23844550ea003485403103051c20cf184122ce3045a134ac489c802b420030479c80c6c805400122a141820090180013418a30e2cd730402200c0612033e0b80822b1200e24000282164c89b84818213048951140c00a4a5271840c0286408a801223766149c402181250308d80b262404562a24038d1c061284887011904202600149b82402dc06a0ac6201196829c1b640c04a0f240cd0032db1a4804129195280a4bc27c3009085602618a011518485d40604a14000005c491d8410f28518a50c2c4caf1400aa0e1813632f8a2496a0210450d082084205288115524e6f029b084428a0748112303004c94c3066850000c3aa09153024682358328644c0a050903911c9e54098c05030d8126e046049410502c09d1ce20e22610c6004c54253c283411aa9b0501b3078615c71330488c88012268a21136980124028588a24f4960421c046ea40029107041a02282d19cdc12103803618928a605c0440920821101a10408269c058908145680850aa0f09a8a9113027a826011008208350a0bc20e69009c088200630078b6080039601010142190d12f7080453021900cd00202c302af415f045610aa8e11622080580a809122000012100362a4950323883000c00818c58822a181c4168c82211422d0119b6004a456b2850162186b0823001695018c2505d5e30006a80ad0ea3d23481d0183042c4192a101620c90ce071038e0016200444e90001610a4b08088c029498c019c50206d001048420718502013b0595002804823654211e1021000f32211a4016e8d240a480052400f832515a002220e0850161e8a40471aa040e240802232844c629984c486d821ac116d112218443c868a21c00d2014730a30c60c92c18921cc54042c1400d5cf386215441089b0802a22410944088b914c2e841607c430600001c0d7a3142e19118bc94c2b25883053f02412e85a634330f81281ee2c801008240085f22c234e5c8460017300a1e18a2058180ad0804004b42101130acf1a220b496294128c9024564f806210810de80323380045a068516030c881c25620851a054228d1292100c25016228216410542091098a24070ba26472c0819a712040141054602500834207a4d485180168888520004843442606d04028080087326291531626e222903b48428d6845a112502288c0de158c742abe7410ac44b2c130009de10504067e0041907002e50322807261c900292a04a42690008445096128602041cb843200bc1c119c02861d088280323e4148284088098437c284504a1364068451702625524a1d912c4926b8829022c0361ae2130dc05cf50c100c0989934162af00f0a1545c0b0c102c2f6f204008a48606c3b18054e0154a19b54a348aa0100828f584162230b80d8a55654005b92c4468450100800221116baa759208dd224b1643c02aa765229980c32233a84852803440b68c786008e3393089804ce25658bb518f840002220e894e79c02ca9a511a5071cc1cbc80a30c2102b8d622c9013019d126099a4a7a55407c96871128208b21dc118130883c75c24c94981b0f44257236d2e00f81d096456660e22b01048f826a9125a8794d8ee010785f4a384186140b84038c631eb064060eed2382a4445f806b65212f99363497e09e00
def hi89 : ℕ := 0x2811f008044824488200909222201181502946417054881010b106038d6506084480919a18c9a240384c302d20008a8142c086000c00288200544e82818a5009209024c50a60181180324a286505b70070012ad0340a05d40c22840516e99b040404622581441105c0b0088c0c48040142918a681120091041212142020100f41982c103881240c5000a800a62b1d5059184988041413800044a1000a8089959014303c1448462080502a80004688c250062101c14c22404e440011a42b80240f84043653024114042440060181404a12094706008092903628448a410500824506ada0521741f20c194648b9083426a04133e947840062a1605a304e502d01a5a94a0a04fa804c200111e4ac84be200c308a438b0000846520041c079440317202a00881720c40048a802fa880802871543000910d4428300199000468876819080ec8023650720e188332608a488204f714495a0a42128004020586001041a8584ca0105123a01022864102290941309904c02b5d22225c08908e1a005460102040286ac40408320440c861e112e161280c43000fc340831124144583041201934040584c905010d58a495c03602e04008b0091a6c09a48201b8a08482041760401308d60091003a00480a68200206000600e32023099409bb039220c0085160e580041a8262421a2140222a103e1430648c04186a2cc8c4428030308c53c159652210c612a130758121020ae618791604a05c06430a04a0a1171a8180060600360c00d0a18464309b44c9c06405800c2004005b121018108084441f8408f1030213416584081fa416250920cb6823217409202811c212452260710a0953c24a4c10822929606418068048100a5005492058b3448a0410794620205403b0108c40c9099163c208202552a0e4130082720210800850464b93692248202c0924868282834180050080500051b04c5c0b1010ae1932249340e00291c005401d8c2d9100f418618901e0c40012048016022266610844003001621088b0006c60100a086478008009c8076fd10c2933044018705436853460842062e54068e101a180c01102101990588062c054752421ea8dde50182507088c02919800d0431b7342601b30d424121120414c8e00032011384400730a446100450b20101b0898031422d021ae0256c21119041803b8800d2468524be05806c45052821298420b0206434b4008081418009c40422422412502e60405c18370140c594102d2023200c100100421208421222c028247668014d80062a22381991720a8b050306058820e1a584b41b028004510a09c03112c68b88d8211429080402808c14080140710a684400224462053111202d8400201460c2daa82502421c500106201102e8806ca204c20064b20c9b28014104e49e968388908180582122a8150c56c2180800210088118018c020db50d028200f2c2201016c0d0429a211a01ca405040aca8d434803600013101000a406880050483833b0113448c0c31818c294a814440c0d1c882c414c006085863091c428a03701216298c2c814886246054100c9a910e0045d700a204c15c80703263210a8405880552b808002c3c4203a0188484cb151a0010c007c2800415128c092e60a0020044619620495849a958a2c5182080309c0ae0840bb157388a0d80787026094892c41e40009a015c21c03810600804185331548804e124a01001016088140a414714930245138048644c08c109549632c203a408c000882522460e4000c068820c72058208730210680e421982a031a844510350100a44059105001188d12a018f94600c6416b2d0c3024d2e109a0940b4228201a4180ba03b0b03043e15208124e108c40100480f099806110a90608e22c20803aa873068000a918454ae1c52500206b0a204a42a40d701a5014a441220a2501084c0084149058a94861a3403022009aa287002702e40084031400001618be3224045d80c38a6a00631940a051280105360882005339c2909024800a5110aaa73c6101082e4610c29190b6004e04c98c85561b80b105108c298204d1408a48027005002c6880a11ca3c592202681383801d602840983b448cc2827249020090d0852226400720004200c84020a0045a05c1d509284812b8821cdcd44212006100003250aa4404212601ab446c80737c08490270482260a394816aea1021d0586441e69c0200b3032226402b0c8800906cb70828844404f9ea1122589288882d1c439444810740508a828620c571050403a218940a85240419c420471615c020512e0ae06318c5a6000e0262348094033110366411cb030000e445a80200d30099bb490578a00410502e840823418080371230f4c840f1820fa301830120041002139802654008b05522a10c595b0b88240183a00084463a526807118098043203c423e0414239878c40522613325c5261400031e14876d551401c4415051e2202150b3aa427481c8111008c5801820146c4d44486701a299238510a8e64213724b0c4d0020472c8699184b004b980112108ca01c32407842a138280018e611d0bc1064902b00172a42c608cd154429391486381c5041ca20a001780fd404098c0a830481f01804763e0405288217000c803ad5d0801888e04a26414a06823a8342223c4003611109b0f681400881020651c2ada126588948c86ca0058d0465804816d2411926150096805820851826402250441546582151bb02446428f90902f0071712ad2e02f0448061800a02426020cc1123953000605682224600a110b041044b11509034838457809026005628a017031c13a64088410823000042a0cd9400600887011d0343090896c2083280c09808c84875333384020a82c1358058842c4002125a091c7401bca00057c48018d101106084462032ecc20849305126916aa100080b0143c51a0cc9340494629042184945a21c430923864607424311000d6b2934427648806c22a0b88880a1d27110dac008e9540b252514081742282a4450d802e10c2402a24e052b29d21881a4258101a26a4d31180bd24a9316a38e19cc48a200807015d0e8441802203d25572049d190a008a6c1928444c00d030800452e4816a330b03cc0887c004350a092151a09cc2a61520bf01c85040013413aa4034408262104d45055412e2ca9050f2e1728c05a221a340ab01d2087603148139a1ec9110422104203815968004880e424a588789f028169a27509107422e814487e0729414895837e2796d00a01c980c218725c8ec202342da7912800e5409a8689c000c7143114e20ea01492334d44f55099b314ef8aa3587a4c0036882354318550a63a21f1819092e2840c23610b259455a293841254a30e058900e73130688bc080f2218528941c26864f4079d01a2925198954782744333a6241fcc791158e885a283f2a82fd519007b04187c0d6256c09b3800
def hi92 : ℕ := 0x1c1204c212e1c2e815488a08c31041326300200b018404b09c80a67cc1000b158c200204e090920c228064091462a24300205541184102a02100c02c4100a28402080cd48086cc7940e12030e9019a0681241219c087020140031002cc85800228332001142ad046c009807a1308e1a82a25c0169820074220a91893c70247c0081824012009ad3004a40538004981b0f8845006a10162801c4b288104b716b800009d08215403a88752958749844140816a291116409a5020340004ad800204b20ac2481c4259160400006c13830042e420329020d064408b014206481600658c811131a00822706012408a3090129942a1302882535022808068038428c80407a0a1916042668101e021052c45909156368004512b21540c5248381444900bb18590088021881340c50620d40025041805094220388656985490c0043402212a106010100022016e2240c48406200800411206c6002c0104e88109d8254080f14224a6448983804c030500b630131a155910c92b4a800f05c06264dbb2884140044a18668c201071092104a02380550a0e40424a10073908be226842520202502c34b92c50a4071800e8408c705a2000b42596081017002c940010c62600e10320414d2882811c93010b9a4105443410002c1900f041060cb88826842ae08401aa4000019010c6c00703a010010a252400900892c19a5e226040e224c38490046a053849004d845420041831282a0ed8019801d8c211500206c844400223c2c445284d050a219c190534204b5a8c0c00048009254004825aa0308210cd348218a043c0e003a230511e81765402082002a234029c844016100a15492004200502800acc01d2288a1511037010c20289c6480080049180048b54c089532889342310508a870800680c18c69530a20544a009096118808b4020c59c3000208f180a3250c008d280010d050144850028201400c0536404119020147441ea017c4284a0252412221d3210680a80af159100095061d50401211836b0024b804191022c10a118948a6c0612a6356449540000129002316446025111208536134810426783640025044e7c08314d08088417b600484282922a30c500480624429c4492a92025005410640c018083cc15032d590085000041a2100cac48028003483d0780c81404113024a2907c4068c21241001691147a4a51006230019c4702d28a588881020c89281920820089981142014a40b015800e21006b10190a09a113008c445401240009116a8007581b40404c1cc56507ada20a000a49501068898100b0604c0420081888511020f5301451da054e481020098428c68db88105249961003190ee1762480d8d94420801027443882240888898aa472c2dca131d04c0116012901840c41083628020221701869447892324a0e80c98c606199909d6232349b280400a8816b01a00000818064170484a42801308000284931403de12185004c99e3401880b4090804c001042ab26800d426210294941382e54fc0800b3a80304508c038210529011040603d540a136001681e1d4100d88800844225c904814002018842121e65ec391c02822807611a102008913802a82a401240012d4056861600a618a0061f0440da821080a08928c0540380010a764028082102254459808512202ad3b0853483a8002800c80143c00800636100b430a20c4712583d8240a9a320825851011401e8b902306010080801cb08a0518337054424541202290660900820d611ccd146682360400034180012dac026c0a0870850c8cc5248380c8001341020e8d1042a6111000890809242040c02813442813005d20471958a35004570118a038c20444288390578201a360214d0a8cc02c004a1808708040942160a6e219402b1046000114241015c50037030e05a0b070040d9081e53b2a08b6020220d0c330c161c91140118606a49c500212c025210e010a8c48d84d0225b02091808e6c0900584261a1372801066112212255852000328302d8008180128364808c50d40c8780856c086819090222e11260023cccc1002431120a1480f20c26a91ea2225c8b4689860005c01491448c921e71b8148a48008c11c0400a305441a2cc940356a2a1800a641e66b0988c34963244123009a8c149210742029b83fb184940812504b018c38000054a94c128c28c0f8889900a0f012204a060008541f04204484e80510c9d09e01172c82d920460409999404a0467110812046800d6808a080d005902120415008a041a808012261008104cc352280160060c220a594ce0230942e580101204a00b8106004a8148302432a280300d2a21d8548d12f4050ca30040c11920319012d894217f040409c0ae403004190841258634150aa68a21c89049086521c22b208444113340500244518286aaa102084e2900f0912823b0b39450c0246455891004a43a800b3f1403008d12e14a405211437ba0280609b32a0000485a1c0054a1304062190e9283000065220581acee821302788c98e484156a28103bad400029cb14100884c520802146096033871c1c43f3b52721390127701a82180210128b344082a08c119980982e42745498050cc79222110547604980a22a85506084286a49002cc204a60108044d801c681857943c1619280540284a232190c8c429507384b8172b0614a0da93c00c20483aa90320130e8bd54008b40221025453c2413a49a411689bc080130400404204100808f41e37042a10788ca41013e10ad4cb30002020018c3e0222c609d0c8026705b814001a588281c10c4d85089070a8a4954b6224427cbd831002900603c14ba0094d948072111c383425cc01e3a94634a0c438803489801a120282990442321026482a28005ed898521c2160490e853704664a9b64094ac5022884a4b7c562650a86045285a16e9a445b24150111d898446465c69bc11883c02521029220051088018d65200970a86a4c903902a70d548504ac6c11180a62015076124068080660586380489004f208e854c010514b8c9c9054d0449a00bc21ac20003e105a00c209911803c81120f0420680c1e224a315410a00060b8048a02b0198a1a0f0e61b1dda21068004c4992290524960624a6511208f81a4115dc226404818208cd010c4c13118074d84058125968200129812e4e5291744822017602b304631109de1d21653b2145800e08a10242e809301b3584b048597022c8907c2cc614010572a34406a98e0e602c229490b514a8897a8a83405493634a224d69e8340502650d6ab804818c51216370458a79c86080015324112ea311182020c5c02392a0942c9188234f216cdc1a0090d41951a764a240913840703fc2c12c080744111b9028891a83463fa800f30d7724bad292b253a16892b80422cf1958024faef84634b0d8454b6a53502210aca5d790089110647361e07e86c46412db9b2d53e600
def hi94 : ℕ := 0x30d08c801950a8280000690ca0164119082c724098509101c0c84100d903a804e18552309009f00446c021552860180948a0065e65d08880b000421600130c8ea81800201484962822610a80000212521f16881204a105308b40a804922a00454500821c82281150d870400968d42601104202c3006c40d11589b228184a684c1000610007022008817200110284c600518004481b07174a406100b6c092900a246428200129905c648822001ea8d40d00002235035895034600053f001a6190b08e4c00804086a4004a8b01c031029828a554221c4802a5282b19570e03126000888167242442030082fa9011090825e0712c6008085c2322602380028281687042582428042823242364950cc8c20588d0158206c0618291061a0b09d4005442069042681700214a083048828e8009010dc4139910022810a04138200480b312b004818018314088e100226e4053020d086165069350202411224a16ca5804013406a1010166224070053a42e2901481940148188218942c9112181000e0a00d120010050200e52088180a08156690c112060b06583308d4648009702011e888c4019534160240001004cc5aa985140c1910200425518c14a2c0070b208124626870b05650a61692862060f0cc2240108258108820451d080881c405024848184d910e32611a030c7858340d2424148016e95468a203280d06a20104039201c10027000a1840ea69d310111080a99902603a425068545a06044c80010c308641d451c048a50c42e040092b07480028213401441380280918814030309150141c00ac7004a1801984147700203418e80d690b54425401134004c88c82002332a403b2040581043991a038040019550a23011ab24414c08d122b58c00025006412a18a811a24e10148806380bc0ac96221622cca808004a215812374486882080040891ad00309281076240140681ac2321441e1a8984688c74800610324d44008840c4b02922a1a00090805407811883aa2574c00771c8290204c806130428141a384080c56d1223901d1401012e068d10091206d25201286c00883034f52a801352410282f50080105881039823202888b4000572038cc1654a410120801480611438385421081322b04a6640a00a3325008c001188e088182225012c3c248650080351122e8150240830368b02310850cc4062201180041241620488419d0424f08008604209e1442229c42043c10a881164856722102402165a601f0105692c847a120008525a801408048182414300c709402882283668204c0a60400580723b8528bd0050440524008111c4200582998801805d1a8b0042f08a00042380e9a21a61d221009a48010584948900ac0289e18172c0459800010a004502021141085101f0b2a0c00014460220062c0080228701404c0834f0310042a252c110340e056c0cc2c88884911076a00009a080605258017402c2e92580538cf200700a14405c8701a4101b40c2681002502a03248e34803ac27941482a1a0044c00100690204011600205a1048821c0c2d0c2c8a740a159090b06228a0788023f047923218046a81178134a6200428e87245d89204d4040081008934a30d432262a0890b40c50a63003306c004610250090865a8221a320c5658ba3008200880218502a80d10b21cc4118924c2405d44a24410c034c0391220240a21314a808084b202fc225410014c2d21010912785510080037e6011880b748a401322203291c2201131000908a14024e204c35e73400004902002594c19340e22e050228200ff01300c60a04c6aa0410e010402812860808c0710a0e41728092444784408a7c2c8c4602b0c00a1032534580942409104a200e0092496301002092a0b10998ce4e0229a1aa134800070315138814bca005e421d810ca020221119186a80094101421447c36000648220943d40a09ad053956a8925a508350042c4422e3a01013518050882454113080890a4180400890472062a2848021200a82c8d680a002df00299905ce5d1329141c461218810027e0a30090040008e90365032dc58825001097526e4d04d48f0021c01254002200a8c48222a26026422054300010b40640842451d0002100a0001c6410471319d0760d992411f0100c04c2c10a24b18300022a2c11521b02a000d0b4055210d8a8954e0681a8b6c108c60808a040832c6ca22000b54102c01049080c84a450900318936200084022008c9051b1382ce0e8582423ca18c06210242a3152a0f030b917404a1524458e04c002f712138d1a00193519168c0d09016e4004185204a44030c189634a2b0858080020109210c401e8a43a3102c2008a131e216c15203200b8fc0412781488002983026a3540610318008180b41410e89410912cc2c482042206b5c0824d0400e408948584489280622205392810109861000125040e08610180fa8f1031266c042c6503120441040a9441c0cd1029d026660a603c12c0a5001306107a0a9005704998689880469d01e80c6026317011961a12c91b8408cbc86281d5d69208c0053a0078810a50286c19bae670012c2006a154020880065203918416458884132911658668c327108019df88b10922248382e5e40d1601b041eb0028960704f315210814646c5810903a0290284219a0dce20a2322485a40aa40279d2029802e460ba05c0160402210954020842211028105201466a00214714c022921800b4018e40da96405ca4509880252f4421034004510a8391020e39f80d0424e31082c2208484008586288a033010192c0cb02c202045001052690294849ac07a0d4801251924500404341a464589410ba380561380482e905182250565252c37080a022061056a1509b1e4aa49189a94168e20618535d0425230292284800287010a010502521643b181904746210670e4008a10f30295a03a4288105948286f3a4302414ecaa130058ca2089014509b4202710408809124c2b340219058842c522400741605806823e811c4120630b1c020250a4030899704e0c4d221a147a19c1002c0143c84e3403f4415c60831e0f9400263304888ada746de4201004830ca30690eb1982d0221884302400401d18a35c988d64c2834022af540648d60c602033c892454424710410224cd65202063dcd854c8624201640d000442409908521704f9050112ca755830bf018480c12ab3e41041d03d5988817a2ac20ca1c1f8080340096107847c021a9a454928a50a180116549f832c0d40e0648c24d8ac8a82f44527a52518c11433d860101482a51898d0c2ea5503e12945549a87d234110c22484b686853ba30f0441af00a29024cb3289010e400c21208a108872e520c1616a1700625a8d4855702fa99400a62e66138810602b507803046ea8c75833038374ee21b7102d90c1c54428a0d51877c68896e1d902ec38901893625107d38f1da9e031200
def hi97 : ℕ := 0x40010888e88a10207881060005082830c8252148904d5a4642836090900300e40c7a0d5860a86390a1a8654191022004412e87050480889a8d1202f89280905c2553026042072c2009d48c800223033005640c80322010113243108120009440d20f80504218001149a4000a460040c22182644185a00288480b28218255092030847987a9302603040807001603920200054809ac110002408049800501183d0036420900003c5462848b11c224541262085000c5a1131080248c8a5c028244402ec134119408816924888591442a019b02644d0251260a8340c84600ec248c180a012062160240d061048010918112130a50885ee530f5055000ad9000207b4c901297061a8051400650e0000ca0a0045888b9160707448a21d7200204409a5c4048162b409e9d0000463320010100d006f1148034060100028440e02345087904202053050040c2c02a0940a0495888801c20841108052a80c605824001d8b02102e6c54c020008f445910a330410803820600ad208600186b0042ea0142291c110608290192431c00600180a0040801c12659818d2084c7000a84584b064a9821122458c493802846897044001608e40f20d0330000a0220510c5c93280166480d02286024a007300580014012a5010c0024b407701004030038e304f80bf352264039214861604008249485003014080188058801908050d104304008488311320484c05346c2800138449402500913082204b029c0902a012980370a081305b010804889c3110048089ad402801c20274607405084c180d2c0a10870a1c0ff00011615060816200311aa0a443838c69042348101811c2368e8157982150080421094048081e3431b0c88620801061c9008a2392810261050184706110929820850a09418025e0280000d044b1002126c0948cc172a18a116c0c273c202440020c1012e2470880038b25c049400020404890ae84a18082d1234b654108140a2020809512013bc054209a611048996098020ce001b805a26e08c021108e811590444804d9028440432030230022c35810607f0c20c136b402044d68310842089d1466e22501c0812b06210b360408588168a8108609681e92440e004040102000b400541c8380013230445c108c41409f4000e4440868042204245ac258440a6480d83334c420099868472650d3130406044a9a602c88386400709094108147038404cbb005b8218a4231020a0d24810422149200081228146813b04a211823097948e40521638688000a02696a409100c702401ca02622c5541036c1c84050033e0009650521d012821819041c08192a0c234870821a142340a59d282028061c303507c06182ae2044c009281060e19400b20154929d002d01414862006002454100a00ac1dc1082c1c0b20a13d1340481003804280a51f0c616030800138120464a2b0d3028044130450040c209111d8508790233280842c12b0003001280c6100c8a00910c86050b0e5104e910881a3080089a1441025a9820511da05514012022f19052620f2304942081082a5b001c49045c01088308064081064b2a488223c682178c082a300800c9168600c00d02743c01912401440c861603131a00fc438817f2ca0110b402ce092935046651002016204290a8a01424e90018a1328d880481d004108888fd100860040ac6000109680e6a0049e02301c01883921d09852d9d0c00a0900423b23080241689000a8a5012c821608436a110c02554c891002c28040a21206a844828530189e4245204811191c2302a09e1063084e5c2ba14302b90012300548846c05022e4e9e1b821100343a03c04000120830658785840104867001a8745c6ce402a41454044880536a04410e2292f49e4450083221215018b24620408a484b40f00608415c8817f002000d112034129ad904a06060230090a281240c091344428660e9060582684910504088406911153208452a9c2aa80086184542180108454c6028002c066a6040c0180983290022c34ec05051d01004000a0e016081db0a6c5501812680006e201c5a651544dc0403204002ca53292288009a183510261c2026364041291b80144281084c2e0615019066927610435e08c830201243c2ad889014014624d812410c05c8291224a8002a1d714a01c660032a4000403692061803e1402729c04080d0709c8090eb406d19822850d4ed52b08b010a80462830140848ab82460064910571709a81803602407c2d0c050c414e99015908a0b50480180c43420a11ca984098061a101421e13843e02618008a16cc081c2123f01030034ee84821933808402b0272308f832a9516260c69244010548ab305362030101a8448e488290b4084d094050300d184604019c36019804422070cc160290c04fa12c73c30c0502160c12d0c03a20805022a032501843806a612f11a4a1c16028992081002044732c20842c184b49280630f224670a5952080605009c091a84d49698582006aa044391047a67d462920cc4205c1000a8068490710981508820642089429a001842200904452cd24003010980a93230a560d403c0062a464c8093821225d02a8b1025609900405aa1890101486a5854a801d0261631c803e40c060611909c9432f6418310189f649a6989085148008475006058e10f43b0488338068515348012292a26220011b81164801f0176048d4148ac072682964000314c00012301540f5aa2140484790907131220009b8a1463f91a28848c780969211e82051426012840cccb2e38455c229210c83d804000456820838a8010f71c1bb5044728419b000e729170091388a102804302c10202d9272884500502984c98c0c44a21c42510810c24590190734290ac9246864cc301441e6088d5a091b2338c60160a07548b2ec14cd00409a0542860701912c6424220a24788410e83642a0346086c742059121902ce0058290855e65902252258bc0510142161148ca14042031192684e46e8d11666021484332006a1986891c19a4e0322252105ad0d1a015a005efa0220689c3010262e31905ac50c2ca1a400553448161bf3024b288213308e3083c0b3648028ce1a6710280c10032a232cd22c12903051e8b94406819a04530c814a6180132e284520976c40c610ba4a81a53a14a0ca141c3b3008606504a6908c0a086a50328844c42456881b5953081004a1011c30be7109a1c07649f428811280801ee18e16c9016d256658ee58308007af98f4094052608ad809480811bc03e1202742022960c2c838a10196c886282a07898511826606641078d42d204c990813742790cb880489850b18a038860a43d4192b146b004146d98089400780608aa42004ce1943475e44d4c09a3010f9049264790444221c85e82f9051636b4088578892f003de18655b03c17122931aba0d51dc3888344fb464ca5bc89a967341bc45baa6c6355000
def hi101 : ℕ := 0x1c2aa532ae20459007a2698052020e4cf0880404100284021113c22802363028304c0804094299859052c60312800323a741723440064590b8984981612c0410504540101278a9008325544020440080240280848cb022a00102a21c44612229b2004140512550ce51408035840f89800d0504201098808433470a710488050e0ad480c21aa3c9224094053012208811e00227418c311d00880200b146440655451004ac20020189540c1009a02220084a80c80a01d4c20232440b0869640c04346104c3028083a211084da0ca034002c51c911401009c708b5028a85200180340802011104e4451120603048d821612340081202d0a4584780021488111002c032a21581626c8800a288046a200701a000a0c49d304088060630850402981200170239905a0a1024910c8c2540c214c158026420a6080168888148504104d81c84830821d41180490601258494a2208aa00147020041023542d889f34c200810292214d85f8400730149840024a0a02d1b1008588300e00111128211290044434c5d108792018f23a820c13019206202c106300f076d44080554e0a18079bc00400931227322021cd10151013c2022a0604ac2c81240000095a04500a31b810041623046041584188b0231034651041802942cc4e22208040986927208524628085c88540801a140201a00993840a8442d00200814ca143040a1300a014a4798e204420501cc209140420e083050cc442180823a11c421a20de149030aa110408e4081244b4c30ab503a8d02931024c70de110016a13cc081200821d4889020e5808c0040482e1142595400302294e08404cc500848420097144604010ca0581108810b8aa28200020949460100c335912802810a92488008340a5318860009424a099859a4a038915ed8884c40f4033d6160d340900404822042a20500d20708366005895480e10aad5430242140501c85800202c13075666e600e18c4041002118212018d80390040f01b60213420940d0b45664680200c00cf00a83b010a2a4411c00f0c0002b07484019e00c16b01388882c4c09084182805801410ac1634891071011ca404841f8182095002a01203c40a03463003c0c13001c199a02400063e1601025908480324a000220cb8142b4a45068213008f40a3003c40b00001648456010a003104e8698215089a0d403f0080840185326200dee896108119508c04466008405928c401252291a64380409801c0c83431048a4107a8242e805840902104841bc94401a049430d400280020090246228900000140a121be002282408228730305892d84a81b90a0c1060054301621284089600b008da82f040698408160a0098090d3a085360388419049043118025010f6d692840804c5121040400c1eaa1064865980a1804e6241d00a21c4c4989134c2921d104a044451c02220800d0ada22090c819014234428540840462840088a4212021430dd1009e420a330586cd42202002434210c449000482204018ea0a130019c114aab4548e8a08d9640b0491542a079030c852220924481e9446500a1859c64848219a900234b152a0980a878900914342704452481d41242e931422501e02c2422a881124014a040b30022021759522400c00462250208c681404601c4c4f0880124a281094d340c0186142410a64b0068308ab85c310012a41d821026c100481251c804d29a40356820b00c65240c4230801468f48400207c2002488b3980107001d0028cd6aaa30d4131912606d4201000b8030c78f11850a274c1022a000c040424115816108ae00380488408910a6901421422631005a0e4ae7b00201a0648d8858135e85a8c01621822c02603b5100e00c00b116201380124c2d0402191024e010da243124c1bc0580b6c6c0c002082a20222a753068da807c5ca4400314b0a088440b00000c01c5a721d0170898770241d44422c4c610184a0d704b50648b8218414409000c06d41b92118a0a05032705c131830546b8a441088a064891800000207291b2091c2c30d214148409836820580038e2a17120600be8002aaa08c5860092b60c20ed2d8f649083041622104a882080644811411c5e0028743428202000f364c04101520b80701225800a080afa8058c40010328104c088c00220458520294752070db2cb30054902962218101493cc03a82507a262801ac4c3441985490013710840c3a0a120883d54326642685022913c4821098850d020922960260160228081328002a9040440a89d1c07000304613c002210fba914427550233c148089aa2a00121452e2471581001a20a020d00448281f248400a42142405859c6440cd0602120dc0f075275006410869810b804882025222308058422e215430219500c946891c6028c88b011188809c08003aa218318c6120824248e452e4c0a130b2006808a18350406d910c905c688c011270a115023b24a0928ce9cc094840090a14fa115002404b4db42309e400508ae103036890c28025003404523047683180912054248288854080154036303aa88758403440202092c73809ce02634b008c530c20e0059d903a0e80209824d5900050280428cc6df93593589082c3900c20f41c01c00851498a2065c5ac28912202831e10b142202954b6144001008041532689400082581c15090a2a2e5986044250208092a93186b46318809ac81511423484cc090044223a00124e70061d800aa0c06119c8407882908c0751f4800210c22582500103b0202548e34c0901b0460a430494111140626008ea16112654875b8444c8ada518317250482026092e70808894346340c2141843d4098027460647b0084a2401908117304649892a01ae4d60ada5c609403aa4602019c80e424064101b890c8e4c4a30670e9a8270c63009200d323248134be2ed6564001411239027584210082a904b882154025901217084ec7123068c9418404168e328498895543e020047662140081a009091d4201d040244902663380ac6cb960d80144989520c080c831a05e00c099050607416c0481ac8615630026c6008c2161b2a9520347210855028ca0824198005c42ec58b03a17300655000c5ca00cc009905c1a1c9b7000aa29990d0740c397091660068ca3b511802114916e49e00004ab3108ec429108014b8ce890e086249129820945593608664ca411a2185a63a84109e348c0597236052804a48a56288084306a504ea1413c45604a9022550282c44897d0a0491c00184a8704e3a4b58091480a612b8328801ac2545b0d09a9224a006327d2dc6305911b002d296920021ed44e4115468268be04d55a338218de0b00c4b62c82423918420c0ccc8c033d02307143ea2360c4547a8455500e545a224424f8cc016456c7cca1083c06d0171324d6ba0612602c6175298163b8ab923817214c3c490fc22479532b592a4855dc85d422ee0731c812cfd800
def hi103 : ℕ := 0x25422d80b100004461029c4008a14018137d8104b4005400050c20aa044008c324a216c80ae9220a6150431606420056e23800ec80763870c4c85428a22b8a500780102651cb013878062037048108400820e0568040c231000c08421b02798285888101aca684898815030084002486004400080802b00892114848403011250935c30c21c069104808318525dc80046819089a5876080162821190a088126260420c0507819ae41241b001a0404b0c9074650220054148059112930876810390600805740383929c8283220300c1410a2238a10108221682458888a0c4031280070208cc111d90808289817662a6809004716019093820104c10208f8250831a88955f44084a085100061851480421a0028154b29ad35201432029000e22b845c309414446841520003a2051584a0b86f45890261080544114712004868ab1224083004100a5480a089010828638916d0a41232173ac4d84701406298006221548c01680801923100034448a180a21471260002002a420708c40244129150004008206c800812440a9289b441640009a08524d9c2813874422c300c91880440613067a901c60b6208080602800121b51018e0ca805148d24a421596140724e2480204312610401247f0075518041a400087831020060c329013a2216a8b24006a4603050140a148aa1080550662bc000b3488210624084069004022a452a00506461203324245c01c90c014094c00210dc001d280e094150201410f2c413a2900308014d20c6802ec5800a17c800489032521c4508c2020a00858da18023094b1412aa24ac1130a8424310804ecaa04404b30261d8e8471c0999112022509a0101a944af3000349232f940181910614007030242140ad32405a0981820a5025a420a280405e01a1060c0060780404024000438000cc30a7048014c00e40123063c00d842084300421962b4e01410f86387305190d480ca40006b00c90064ab5200189000ce75e090150080f2288b2a055400358c814182014002e0514bc898808488219e0a615003401b2230328e80481402c800423200c449003aa410488130281020df4268013a0304cf006122d289491456225d01982320154421d24000e094a4011c71031254208404480994063408e2416022b981045620168689207121c1002021081842002a2881684c0425da4382c80801ec0800b9419e209b118c24e031488210b0640442690ccc30199162008812c8905041c810920066009c80c461810063a810a25951a2b2204c00102a000c4514822320ab8890ac04602358932241422904305082c300f84a4da848d29b85803807612628e00d08004440321052022e0189040222421395183c0cac344c00021e0088c00411058181ac446a010020e5038014810724121cd0424d226e00ad01a11824970a0274047042919000e0078148308091012002f0510d192129a014089042461c9400220c00a01a234294de001a051b072c440ca20a2910529a0825d0000d516ca918c88e4884cc1416b1c44d421005190b0932b4029806883184012608111a642654839b890663200480d4805000a2d005a504a82e401a7a04824000e8214981e01272026318460291e0a2a5e40144404008097430213118c05ca080016889c014a002060840580284045906c1c00bc1ab80080c4d0300719ac29851a03600c0100e91088000535029a0510218050200156813444a04d01c3604a1cc003103c980bab243280b1c4b6a3821185a1b2008c5c119182185f4028b8414848033020c00a1c0a401e00952d00f0200a0890102864600800420c1404f08e402690801d152c60050a3442a255c017032a11840a86600d50c909240400c100504802c070a812089408b021084129c90001c88c93101b532c28401c8112418038106e22e45693c09629805a99280d008124152c2003a38942284dc10cd112620a80434d09241a328090688041040ca1493a0200888404e805770244a0a89220a808002036c310880c650018042808160a40132f86488388e028516740b481268c36514826060b8828010634318188b458e00115024212868f038419e188810004481849c80035263059b003d2424992c0580220a12e64468416108228c454480007304888437828c389458a90c24002783b0a852cfaa20322060080004dae0cd40112808900d876430921308a0026499311826320ac0c00278c164001c848282ca00037a091c4f168308c4cc29710d28700c140250898080d1462824a330058040166804016e805d0c7322d80602114a8410ae8d820c808042943840b100390142a14ec895490011309381782fc8022f4a8059381880281519a1054f24c0e280a0c287102b0424c94026298204364241d70441a4011230029114480906c92c451d4240681880c75c4940120220568bd168613502e891a5a224314a2ac2026b441600d14480833814424c5cb030419e808303001165c50122d18a024210201007454e0b063442db420875424c008d14ca000810190b8a24b10a0100b100724919e294201a678e1210f1e80524000096b46202111381500c2c738833028c40401a0d2111a31f05028416e05820482d2836a042494aa2880c8c2191043510608d0bb06986303e83c710804281a50341dd009cd202030af99b4d4548400cd6a42010a015240909593681441d18882626881199005340839448680104011b211320ee1231200ba0286218803cb1c0316102c619502cd49c2258006a462280c98fc46a01460069108a68548123808412d02a232054289106584b0208a63421292c85434a409118cb06402078029540eb0041421704e48304820418418aaa146b7d083004344a1120b3200011838811d8434213ae498141c31401a0918000926c044478238604014b90703222b801000424f60592ac5186e5450f02c00845d00630205c2e18b1961009e9635223083a8412f88040025020099d170002d2a048714005a069243055a024cc200f070221b9be65682c889816400ca0032fc42600950a023d484c05a455b8398602c565a870c2824220408a510a490e08d0181326110613a05ccc4c023ae17443068144240d4503af3002680d02867601880c0046a0ae18f21819c2507192968c124e1b19034e498a0534803a9920c06566006208c418c20c21a52129e4389184445650c01631051cab91301a200530782267b008a3a1b8439840587265312585609601c550820ac248faa2b110c853a930742001d63407041e1b51072aa04c421740c4b414c20509a0a5c22fa226d698c2774da060422f6738888ac914440325802036a0064041411a0c39730922ccce05a241302c584a9bc11091045b050041503586d20ec5801864696f54288846024e1bc17f080c39060c50d236c292891088a99d1327ca1590918e2e6e55ae36811009077b605b01b4ac13409ea504eba400
def hi104 : ℕ := 0x2221880103440243c8235002030189102582009038234b00e0e000f220a900c07251cb0c0820d304a486112405c810081204423042d00010808cc0083188529681a60c03450e83801419064afc2464b9bc00232ec208001406c04432220524184960013a4ad1c83200228d0c2348320278000804fcb214085163a46505184642c28a42cb008418c03c3452825358f2008084990086104d880a482803a02283444266904100304828121706046901a8051c8038922ac110b90260e6212448891006a0044400ab0006ec493a610c14460824082ca8dd0086304010c3e449001984b411464547808013800d612a006805437800428b19ca8211249a5928202226305110021200d90038700610640870041040533218e81886212200580062b4054021050381b81c9a3908060040110b410a8a114850270354cba48182444a001001029880200524041659420460207908554049460a0f444725490632a2d54618106888605208673a2004880c17048d1224c220391880dd19042020860184a548021d6982095624010a1b5818294c42085185d2602001108c4420211c1342425a0900200701590da00420860c929202c280a09e200e228001c50424c1011534b28800216b5643286500711809d70038002840d680c2f4010068410f4004991292089551002e040500f0202128168048216c031d038d4620e200181650802810112720825d020905a2c4d49016f001c460020a088c2618110c939503801040e8a412463a6080388125c2147480218c0041d2843641cda1ac4448038200d0136d151020003c0f0380154a608064a5e07240855902380468d69443081848830358e3c1082840942c02d1282a0100492180bae1001881408544650c21a210dc4202502419810d3120c940113234010011051080c3000099040a21312704900e49814001250088195014280952425000909c8a6014b1142294248088009060c40696820604c935209b12a806ce4088100005e103e1047150b2012608104c1aa506860072c8264918e212c194011428a720402c8b1007202b05500d620815499200fa2080a0391cc225b81423008284c37050a2097e20851098094902632260200000c49005e3a84404902485949ce888c83810ae0124003782190d802c302a7088082010320b10080200dc48004516501a4338082c3100141632c9c2b0a843a684902d2040445092511e8114000fa40886803b912084f40330002a88c3400e49081485288380109261480b0214ab9114a82850a8000d8c0c8c376054581ce981018368a2219160e84d48840a05f10218d06a0318420b410418a2a80424458e88350bc0443c84478a1744280200412839012644750d18a52048542810900a1405b02415c5a1c08140288812004602848804008204045343926461b0f0204080a20a42d8238b400c0021a6019181050600855e342182811410404a400d211ac1929a00011e09888010290042869a7186508708622b244a988400c024277420a92340c15a814106c0ac620c94881381382a622440a4a096163d05190a644190361340580004a84c1c2bc43ab15216c80140532968a80626618818041a501122a4c50240c84019a018002b10cf016550240248802e8004c5000002480843a80402e08e80a294600840400e8a0900a982380e4602297486204115522014044a241208d043afc004085310b039e4c92410b3025601992348424c809990d884029176082ac40232414c8455b2c8640408111542a221d8114846a860441a1200405c50292980848105108abe10b2086464007401a308100a38c2704880f7840028888a005a59482020151002e8830112122a99cc1860164586a12201020590b001006a84430e3c80491427b0cc50405b220802343c02a430d10001325304d1ac256000c21829d71c28014013025018444971022488900902eaa1c400cc360941b10e0442478a902976c8281302b204a413c3052a218d6b1901f8000a5230000418840b2442630129df140704358400402d0051430080e04a02d2a0e80aa00e31c0811514b02226964843008d58629b037ca480b901012905412380888052ca5009007088060008034593c20006ec1124c4286b4230001a22217113851005400352180e0c7088e21c2c0120456140e08888c610420011804e4320441010ccc21580e622c1a0082014684c4920ed1407a000b8a4907a9009400a0640808005a0428011302504145324008c81dc680b1403714b8461064c0168216205048090449eb5d098a8206428143d402a104800936a2244e6a16240900041b049000c931c204435550072508065161791088c03ca48438c1430a872209cdca0404c4900b70940d2260e01c04a8224048a9456000032c80581492b2600d0599c883025841cb81a008c7080a246480821583ad016c10161a2098f008d303404684f08027442bd0620a194489760006682501820948e54942891206784080610521a0813055124406f0cc1203898cb644200d0a105c0ca105d2a74000a4cc72b871c008e483311c95c8a8b4120274019202529900401d08c27408019084188021163409401519a2a81e1002c74109e9962883346044400e1d8000980134a601115344054ce0c424000c5b833103010198888c40ac3a945045302c514884a2a8340d23346c2720129b0300245a023f0a0090631150185006ca916062885101c540350240590a8cc0749420706c19080924040820a2a392894022280008651c2c46e42a86a1b00a42114a84109044518a02008128f10451b0049438205b0e010304424e0a0cc0f21da2e42509a4cc29142b09404c15e30c10ac53438028622300441b80ae93c98864464b80b595e62446562a403389190c0a25102459a1812d8c28203767b2824808031663153915a02068989a1e0008e153a824c0c65260487041d0e3964588080e883200a0618e0a5410e612082401e819b09180e6350130aa5045210814f0060502c281280e24c425621299d45a562a04b038b083822d05118001048ce49c26182b41182d4042c530b544523b0cc3425860409b8b9248c60d92406920482c2920062c4a7300018ce0652e2692ab0630a7600cb140ac80100d4163c3402310af2051584d523b222480104c2482160008a15844c200590e2592a300412a08c345109a44da1e44c110600e641321234a405e5b0169a3480b06520a2b91c9720a42b5a4907660c500a9481c02b0c58d34e42883ca1018e001580c603a97092b4e4e44c0228c304c3596b8c9454a1c03211310204b00b81940998a3410b2525e803340e8a4148126902191db863e4714680da448e2415bd21782a88430f236341542a26e4ae88600f1825b0c3026488c21600f17421314623d0484c0b30c719e8e0430331d0c0dd780a226f3919a700ae40dbb00d6ac6f1482ea56a600d3351478f0cbc96b600
theorem bank2 : hi104 < (1 <<< 20000) := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Fold
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Fold
def unpackBox (w x j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => ((x % (1 <<< w)) <<< (36*(j % 128))) + unpackBox w (x >>> w) (j >>> 7) i
def box (w x : ℕ) := unpackBox w x 0xd19f2e1bd72cd8ad4e94f992a4c7890e03e7aedd3568bd72c56a53254480f9d345cb13224068b1010101 48
theorem emptyBox : box 1 0 = 0 := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Fold
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.ShortMask
open Finset Real
open SpectralChen.Intervals.Rows.Ordered.Grid (scale charge charge_le scale_pos)
open SignedReflection.Reciprocal.Small (hiLog loLog log_hi log_lo)
variable {i n m b k t : ℕ}
def factor (p : ℕ) : ℕ := if Nat.gcd p (Nat.factorial 1023) = 1 then 0 else 1
lemma factor_zero {p : ℕ} (hp : p.Prime) (hl : 1023 < p) : factor p = 0 := by
  exact ite_eq_left (hp.coprime_factorial_of_lt hl)
def audit (m b n a t : ℕ) : ℕ → Bool
  | 0 => decide (m=n ∧ b=a ∧ t<chunk)
  | k+1 =>
    let d := factor (n+2)
    let u := charge (n+2) d
    audit m b (n+2) (a + u * chunk^(cls (n+2))) (t+u) k
set_option maxHeartbeats 1400000 in
lemma supply (hn0 : 1023 < n) {a : ℕ} {s : Finset ℕ} (ho : n  %  2=1) (hs : Supply n a t s)
    (h : audit m b n a t k = true) :
    ∃ r : Finset ℕ, s ⊆ r ∧ (∀ p, p.Prime → 2 < p → n < p → p ≤ m → p ∈ r) ∧
      (∑ p ∈ r, fee p * chunk^(cls p)) = b ∧ (∑ p ∈ r, fee p) < chunk := by
  induction k generalizing n a t s with
  | zero =>
    simp only [audit,decide_eq_true_eq] at h
    exact ⟨s,Subset.rfl,fun p _ _ hp hp' => by omega,hs.2.1.trans h.2.1.symm,
      hs.2.2.trans_lt h.2.2⟩
  | succ k ih =>
    rw [audit] at h
    let r := if factor (n+2) = 0 then insert (n+2) s else s
    have he : n+2 ∉ s := fun hm => by have := hs.1 _ hm;omega
    have hr : Supply (n+2) (a + charge (n+2) (factor (n+2))*chunk^(cls (n+2)))
        (t+charge (n+2) (factor (n+2))) r := by
      by_cases hd : factor (n+2)=0
      · rw [show r=insert (n+2) s from ite_eq_left hd,hd]
        refine ⟨?_,?_,?_⟩
        · intro p hp
          rcases mem_insert.mp hp with h|h
          · exact h.le
          exact (hs.1 _ h).trans (by omega)
        · rw [sum_insert he,hs.2.1,add_comm];rfl
        rw [sum_insert he,hs.2.2,add_comm];rfl
      rw [show r=s from ite_eq_right hd,show charge (n+2) (factor (n+2))=0 from ite_eq_right hd,
        zero_mul,add_zero,add_zero]
      exact ⟨fun p hp => (hs.1 p hp).trans (by omega),hs.2⟩
    obtain ⟨q,hsub,hq,hb,ht⟩ := ih (by omega) (by omega) hr h
    refine ⟨q,?_,?_,hb,ht⟩
    · apply Subset.trans _ hsub
      unfold r
      split
      · exact subset_insert _ _
      exact Subset.rfl
    intro p hp h₂ hn hm
    by_cases hh : p=n+2
    · apply hsub
      have hd : factor (n+2)=0 := by
        exact factor_zero (hh ▸ hp) (by omega)
      rw [show r=insert (n+2) s from ite_eq_left hd]
      exact mem_insert.mpr (Or.inl hh)
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact hq p hp h₂ (by omega) hm
set_option maxHeartbeats 1400000 in
def valid (i n m b : ℕ) : Bool :=
  let a := Nat.log2 n
  let c := Nat.log2 (m+2)+1
  decide (1023 < n ∧ n  %  2=1 ∧ m  %  2=1 ∧ 2^a ≤ n ∧ m+2 ≤ 2^c ∧
    64*hiLog n a ≤ i*scale ∧ (i+1)*scale < 64*loLog (m+2) c) &&
    audit m b n 0 0 ((m-n)/2)
set_option maxHeartbeats 1400000 in
lemma certified (h : valid i n m b = true) : Band i b := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hn,ho,ho',hl,hu,h₁,h₂⟩,ha⟩ := h
  have hn' : (n:ℝ) ≤ exp ((i:ℝ)/64) := by
    rw [← log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))]
    apply (log_hi hl).trans
    rw [div_le_div_iff₀ scale_pos (by norm_num),mul_comm]
    exact_mod_cast h₁
  have hm' : exp (((i:ℝ)+1)/64) < (↑(m+2:ℕ):ℝ) := by
    rw [← lt_log_iff_exp_lt (by positivity : 0 < (↑(m+2:ℕ):ℝ))]
    apply lt_of_lt_of_le _ (log_lo (by omega) hu)
    rw [div_lt_div_iff₀ (by norm_num) scale_pos,mul_comm _ (64:ℝ)]
    exact_mod_cast h₂
  obtain ⟨r,_,hr,hb,ht⟩ := supply hn ho (show Supply n 0 0 ∅ by simp [Supply]) ha
  intro j s hs
  have hsub : s ⊆ r.filter (fun p => cls p = j) := by
    intro p hp
    obtain ⟨hp,he,h₃,h₄⟩ := hs p hp
    have hl' : n < p := by exact_mod_cast hn'.trans_lt h₃
    have hu' : p < m+2 := by exact_mod_cast h₄.trans_lt hm'
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact mem_filter.mpr ⟨hr p hp (by omega) hl' (by omega),he⟩
  have he : lane b j = ∑ p ∈ r.filter (fun p => cls p = j), fee p := by
    rw [lane,←hb,read_any (by decide : 0 < chunk) fee cls j ht,sum_filter]
  rw [he,Nat.cast_sum,sum_div]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun p => (fee p:ℝ)/10000000000) (fun _ _ _ => by positivity))
  exact sum_le_sum (fun p hp => by
    have hpr := (hs p hp).1
    simpa only [fee,scale,Nat.cast_ofNat] using charge_le hpr.pos hpr (Or.inl rfl : (0:ℕ)=0 ∨
      1 < 0 ∧ 0 < p ∧ p  %  0=0))
end SignedReflection.Reciprocal.Micro.ShortMask
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Fold
def words (b x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => x  %  (1 <<< b) + (words b (x >>> b) i <<< 88)
def stream (widths x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let b := widths  %  32
    words b x 16 + (stream (widths >>> 5) (x >>> (16*b)) i <<< 1408)
def offset (y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (y  %  4294967296) * words 1 65535 16 + (offset (y >>> 32) i <<< 1408)
def series (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => series d i + ((if d = 1 then 1 else i+1) <<< (88*i))
def recover (n d b y x : ℕ) :=
  let r := 1 <<< (1408*n)
  let m := if d = 0 then 1 else series d (16*n)
  ((stream b x n)*m + r - (offset y n * m) % r) % r
theorem test2 : recover 1 2 2 0 1  %  (1 <<< 264) = 1 + (2 <<< 88) + (3 <<< 176) := by decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Fold
namespace SignedReflection.Reciprocal.Micro.Joint.Fold
lemma whole24 (f : ℕ → Bool)
    (h0 : ∀ t : Fin 24, f t.val = true)
    (h1 : ∀ t : Fin 24, f (t.val+24) = true)
    (t : Fin 48) : f t.val = true := by
  by_cases ht : t.val < 24
  · exact h0 ⟨t.val,ht⟩
  have he := h1 ⟨t.val-24,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 24 ≤ t.val)] at he
  exact he
lemma whole16 (f : ℕ → Bool)
    (h0 : ∀ t : Fin 16, f t.val = true)
    (h1 : ∀ t : Fin 16, f (t.val+16) = true)
    (h2 : ∀ t : Fin 16, f (t.val+32) = true)
    (t : Fin 48) : f t.val = true := by
  by_cases ht : t.val < 16
  · exact h0 ⟨t.val,ht⟩
  by_cases h : t.val < 32
  · have he := h1 ⟨t.val-16,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 16 ≤ t.val)] at he
    exact he
  have he := h2 ⟨t.val-32,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 32 ≤ t.val)] at he
  exact he
lemma whole35 (f : ℕ → Bool)
    (h0 : ∀ t : Fin 35, f t.val = true)
    (h1 : ∀ t : Fin 35, f (t.val+35) = true)
    (h2 : ∀ t : Fin 35, f (t.val+70) = true)
    (t : Fin 105) : f t.val = true := by
  by_cases ht : t.val < 35
  · exact h0 ⟨t.val,ht⟩
  by_cases h : t.val < 70
  · have he := h1 ⟨t.val-35,by omega⟩
    dsimp only at he
    rw [Nat.sub_add_cancel (by omega : 35 ≤ t.val)] at he
    exact he
  have he := h2 ⟨t.val-70,by omega⟩
  dsimp only at he
  rw [Nat.sub_add_cancel (by omega : 70 ≤ t.val)] at he
  exact he
end SignedReflection.Reciprocal.Micro.Joint.Fold
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Pure
open Finset Real
open SpectralChen.Intervals.Rows.Ordered.Grid (scale charge charge_le scale_pos)
open SignedReflection.Reciprocal.Small (hiLog loLog log_hi log_lo)
variable {i n m b k t : ℕ}
def factor (p : ℕ) : ℕ := if Nat.gcd p (Nat.factorial 2200) = 1 then 0 else 1
lemma factor_zero {p : ℕ} (hp : p.Prime) (hl : 2200 < p) : factor p = 0 := by
  exact ite_eq_left (hp.coprime_factorial_of_lt hl)
def audit (m b n a t : ℕ) : ℕ → Bool
  | 0 => decide (m=n ∧ b=a ∧ t<chunk)
  | k+1 =>
    let d := factor (n+2)
    let u := charge (n+2) d
    audit m b (n+2) (a + u * chunk^(cls (n+2))) (t+u) k
set_option maxHeartbeats 1400000 in
lemma supply (hn0 : 2200 < n) {a : ℕ} {s : Finset ℕ} (ho : n  %  2=1) (hs : Supply n a t s)
    (h : audit m b n a t k = true) :
    ∃ r : Finset ℕ, s ⊆ r ∧ (∀ p, p.Prime → 2 < p → n < p → p ≤ m → p ∈ r) ∧
      (∑ p ∈ r, fee p * chunk^(cls p)) = b ∧ (∑ p ∈ r, fee p) < chunk := by
  induction k generalizing n a t s with
  | zero =>
    simp only [audit,decide_eq_true_eq] at h
    exact ⟨s,Subset.rfl,fun p _ _ hp hp' => by omega,hs.2.1.trans h.2.1.symm,
      hs.2.2.trans_lt h.2.2⟩
  | succ k ih =>
    rw [audit] at h
    let r := if factor (n+2) = 0 then insert (n+2) s else s
    have he : n+2 ∉ s := fun hm => by have := hs.1 _ hm;omega
    have hr : Supply (n+2) (a + charge (n+2) (factor (n+2))*chunk^(cls (n+2)))
        (t+charge (n+2) (factor (n+2))) r := by
      by_cases hd : factor (n+2)=0
      · rw [show r=insert (n+2) s from ite_eq_left hd,hd]
        refine ⟨?_,?_,?_⟩
        · intro p hp
          rcases mem_insert.mp hp with h|h
          · exact h.le
          exact (hs.1 _ h).trans (by omega)
        · rw [sum_insert he,hs.2.1,add_comm];rfl
        rw [sum_insert he,hs.2.2,add_comm];rfl
      rw [show r=s from ite_eq_right hd,show charge (n+2) (factor (n+2))=0 from ite_eq_right hd,
        zero_mul,add_zero,add_zero]
      exact ⟨fun p hp => (hs.1 p hp).trans (by omega),hs.2⟩
    obtain ⟨q,hsub,hq,hb,ht⟩ := ih (by omega) (by omega) hr h
    refine ⟨q,?_,?_,hb,ht⟩
    · apply Subset.trans _ hsub
      unfold r
      split
      · exact subset_insert _ _
      exact Subset.rfl
    intro p hp h₂ hn hm
    by_cases hh : p=n+2
    · apply hsub
      have hd : factor (n+2)=0 := by
        exact factor_zero (hh ▸ hp) (by omega)
      rw [show r=insert (n+2) s from ite_eq_left hd]
      exact mem_insert.mpr (Or.inl hh)
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact hq p hp h₂ (by omega) hm
set_option maxHeartbeats 1400000 in
def valid (i n m b : ℕ) : Bool :=
  let a := Nat.log2 n
  let c := Nat.log2 (m+2)+1
  decide (2200 < n ∧ n  %  2=1 ∧ m  %  2=1 ∧ 2^a ≤ n ∧ m+2 ≤ 2^c ∧
    64*hiLog n a ≤ i*scale ∧ (i+1)*scale < 64*loLog (m+2) c) &&
    audit m b n 0 0 ((m-n)/2)
set_option maxHeartbeats 1400000 in
lemma certified (h : valid i n m b = true) : Band i b := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hn,ho,ho',hl,hu,h₁,h₂⟩,ha⟩ := h
  have hn' : (n:ℝ) ≤ exp ((i:ℝ)/64) := by
    rw [← log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))]
    apply (log_hi hl).trans
    rw [div_le_div_iff₀ scale_pos (by norm_num),mul_comm]
    exact_mod_cast h₁
  have hm' : exp (((i:ℝ)+1)/64) < (↑(m+2:ℕ):ℝ) := by
    rw [← lt_log_iff_exp_lt (by positivity : 0 < (↑(m+2:ℕ):ℝ))]
    apply lt_of_lt_of_le _ (log_lo (by omega) hu)
    rw [div_lt_div_iff₀ (by norm_num) scale_pos,mul_comm _ (64:ℝ)]
    exact_mod_cast h₂
  obtain ⟨r,_,hr,hb,ht⟩ := supply hn ho (show Supply n 0 0 ∅ by simp [Supply]) ha
  intro j s hs
  have hsub : s ⊆ r.filter (fun p => cls p = j) := by
    intro p hp
    obtain ⟨hp,he,h₃,h₄⟩ := hs p hp
    have hl' : n < p := by exact_mod_cast hn'.trans_lt h₃
    have hu' : p < m+2 := by exact_mod_cast h₄.trans_lt hm'
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact mem_filter.mpr ⟨hr p hp (by omega) hl' (by omega),he⟩
  have he : lane b j = ∑ p ∈ r.filter (fun p => cls p = j), fee p := by
    rw [lane,←hb,read_any (by decide : 0 < chunk) fee cls j ht,sum_filter]
  rw [he,Nat.cast_sum,sum_div]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun p => (fee p:ℝ)/10000000000) (fun _ _ _ => by positivity))
  exact sum_le_sum (fun p hp => by
    have hpr := (hs p hp).1
    simpa only [fee,scale,Nat.cast_ofNat] using charge_le hpr.pos hpr (Or.inl rfl : (0:ℕ)=0 ∨
      1 < 0 ∧ 0 < p ∧ p  %  0=0))
end SignedReflection.Reciprocal.Micro.Pure
end
end
section
namespace SignedReflection.Reciprocal.Micro.Pure
open SpectralChen.Intervals.Rows.Ordered.Grid (charge)
variable {m b n a t k : ℕ}
def segment (n' a' t' n a t : ℕ) : ℕ → Bool
  | 0 => decide (n=n' ∧ a=a' ∧ t=t')
  | k+1 =>
    let d := factor (n+2)
    let u := charge (n+2) d
    segment n' a' t' (n+2) (a + u * chunk^(cls (n+2))) (t+u) k
theorem append (n' a' t' j c : ℕ) (hs : segment n' a' t' n a t j = true)
    (hp : audit m b n' a' t' c = true) : audit m b n a t (c+j) = true := by
  induction j generalizing n a t with
  | zero =>
    simp only [segment,decide_eq_true_eq] at hs
    obtain ⟨rfl,rfl,rfl⟩ := hs
    exact hp
  | succ j ih =>
    rw [Nat.add_succ,audit]
    exact ih hs
theorem extend (n' a' t' j : ℕ) (hj : j ≤ k)
    (hs : segment n' a' t' n a t j = true)
    (hp : audit m b n' a' t' (k-j) = true) : audit m b n a t k = true := by
  simpa only [Nat.sub_add_cancel hj] using append n' a' t' j (k-j) hs hp
end SignedReflection.Reciprocal.Micro.Pure
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq.Tall
noncomputable section
open Finset Real
open SpectralChen.Intervals.Rows.Ordered.Grid (scale scale_pos)
open SignedReflection.Reciprocal.Small (hiLog loLog log_hi log_lo)
variable {i n m b : ℕ}
def count (n m : ℕ) := (m-n+209)/210
set_option maxHeartbeats 1400000 in
def valid (i n m b : ℕ) : Bool :=
  let a := Nat.log2 n
  let c := Nat.log2 (m+2)+1
  decide (2200 < n ∧ m  %  2=1 ∧ 2^a ≤ n ∧ m+2 ≤ 2^c ∧
    64*hiLog n a ≤ i*scale ∧ (i+1)*scale < 64*loLog (m+2) c ∧
    ∀ j : Fin 105, Nat.gcd j.val 105 = 1 →
      count n m * 10000000000 ≤ lane b j.val * (n+1))
set_option maxHeartbeats 2700000 in
lemma certified (h : valid i n m b = true) : Band i b := by
  simp only [valid,decide_eq_true_eq] at h
  obtain ⟨hn,ho,hl,hu,h₁,h₂,ha⟩ := h
  have hn' : (n:ℝ) ≤ exp ((i:ℝ)/64) := by
    rw [← log_le_iff_le_exp (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))]
    apply (log_hi hl).trans
    rw [div_le_div_iff₀ scale_pos (by norm_num),mul_comm]
    exact_mod_cast h₁
  have hm' : exp (((i:ℝ)+1)/64) < (↑(m+2:ℕ):ℝ) := by
    rw [← lt_log_iff_exp_lt (by positivity : 0 < (↑(m+2:ℕ):ℝ))]
    apply lt_of_lt_of_le _ (log_lo (by omega) hu)
    rw [div_lt_div_iff₀ (by norm_num) scale_pos,mul_comm _ (64:ℝ)]
    exact_mod_cast h₂
  intro j s hs
  have bound (p : ℕ) (hp : p ∈ s) : n < p ∧ p ≤ m ∧ p % 2=1 ∧ p % 105=j := by
    obtain ⟨hp,he,h₃,h₄⟩ := hs p hp
    have hl' : n < p := by exact_mod_cast hn'.trans_lt h₃
    have hu' : p < m+2 := by exact_mod_cast h₄.trans_lt hm'
    have hv := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact ⟨hl',by omega,hv,he⟩
  rcases s.eq_empty_or_nonempty with h|⟨p,hp⟩
  · rw [h,sum_empty]
    positivity
  have hend : j < 105 := by rw [←(bound p hp).2.2.2]; exact Nat.mod_lt _ (by decide)
  have hc : Nat.gcd j 105 = 1 := by
    rw [←(bound p hp).2.2.2,←Nat.gcd_rec]
    exact ((hs p hp).1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by have := (bound p hp).1;omega))).symm
  have hcard : s.card ≤ count n m := by
    rw [←card_range (count n m)]
    apply card_le_card_of_injOn (fun p => (p-n-1)/210)
    · intro a ha
      apply mem_range.mpr
      have := bound a ha
      dsimp only
      unfold count
      omega
    intro a ha b hb he
    have := bound a ha
    have := bound b hb
    dsimp only at he
    omega
  have hpos : 0 < (↑(n+1:ℕ):ℝ) := by positivity
  refine le_trans (sum_le_sum (g:=fun _ => 1/(↑(n+1:ℕ):ℝ)) (fun p hp =>
    one_div_le_one_div_of_le hpos (by exact_mod_cast (show n+1 ≤ p from (bound p hp).1)))) ?_
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_div_iff₀ hpos (by norm_num)]
  exact_mod_cast (Nat.mul_le_mul_right _ hcard).trans (ha ⟨j,hend⟩ hc)
end
end SignedReflection.Reciprocal.Micro.Joint.Seq.Tall
end
