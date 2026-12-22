import Conjectures.Goldbach.ZwsAllSpectral.Reflect03

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

section
namespace SignedReflection.Reciprocal.Micro.Joint.Eleven
def primeOf (x : ℕ) := x  %  65536
def binOf (x : ℕ) := x / 65536
def read (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if x=0 then [] else x % 2^26 :: read (x >>> 26) n
def valid (u j x : ℕ) : Bool :=
  let p := primeOf x
  let k := binOf x
  decide (256 < p ∧ Nat.gcd p (Nat.factorial 256) = 1 ∧ cls p = j ∧ p % 11 = u+1 ∧ 460 ≤ k ∧ k < 704 ∧
     S < p*flo k ∧ p*(flo (k+1)+1) ≤ S)
def check (u j lo : ℕ) : List ℕ → Bool
  | [] => true
  | x :: l => decide (lo < primeOf x) && valid u j x && check u j (primeOf x) l
def tickets (row : ℕ → ℕ) (u j : ℕ) :=
  read ((row u >>> (442*j))  %  2^442) 17
def Checked (row : ℕ → ℕ) : Prop :=
  ∀ u : Fin 10, ∀ j : Fin 105, check u.val j.val 0 (tickets row u.val j.val) = true
def charge : List ℕ → ℕ
  | [] => 0
  | x :: l => E / primeOf x * R ^ (binOf x - 460) + charge l
end SignedReflection.Reciprocal.Micro.Joint.Eleven
namespace SignedReflection.Reciprocal.Micro.Joint.Eleven
def packList : List ℕ → ℕ
  | [] => 0
  | x::xs => x + (packList xs <<< 26)
def certificates (u : ℕ) : ℕ :=
  vec (1 <<< 442) (fun j => packList (Fold.traceRow (Fold.loBits j) 11 u j 65536 460 704)) 105
set_option maxHeartbeats 320000000 in
set_option maxRecDepth 65536 in
theorem witnesses : Checked certificates := by
  unfold Checked
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Eleven
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Eleven
open Finset Real
variable {p x u j k t i : ℕ} {l : List ℕ}
set_option maxHeartbeats 1700000 in
lemma exact_bin (hp : p.Prime) (hk : k < 704)
    (hl : S < p*flo k) (hu : p*(flo (k+1)+1) ≤ S) : bin p = k := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hl' : (S:ℝ) < p*flo k := by exact_mod_cast hl
  have hu' : (p:ℝ)*(↑(flo (k+1)+1:ℕ):ℝ) ≤ S := by exact_mod_cast hu
  have hl₁ : 1 < (p:ℝ)*exp (-((k:ℝ)/64)) :=
    lt_of_lt_of_le (by rw [←mul_div_assoc,lt_div_iff₀ S_pos];linarith only [hl'])
      (mul_le_mul_of_nonneg_left (flo_le (k:=k) (by omega)).1 hp'.le)
  have hu₁ : (p:ℝ)*exp (-((↑(k+1:ℕ):ℝ)/64)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (flo_le (k:=k+1) (by omega)).2 hp'.le).trans
      (by rw [←mul_div_assoc,div_le_iff₀ S_pos];linarith only [hu'])
  rw [exp_neg,←div_eq_mul_inv,one_lt_div (exp_pos _),←lt_log_iff_exp_lt hp'] at hl₁
  rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _),←log_le_iff_le_exp hp'] at hu₁
  push_cast at hu₁
  have ha : k < bin p+1 := by exact_mod_cast (show (k:ℝ) < bin p+1 by linarith [bin_log hp])
  have hb : bin p < k+1 := by exact_mod_cast (show (bin p:ℝ) < k+1 by linarith [bin_log hp])
  omega
lemma large_prime (hp : 256 < p) (hp' : p < 65536) (hg : Nat.gcd p (Nat.factorial 256) = 1) :
    p.Prime := by
  by_contra hn
  have hf := Nat.minFac_prime (by omega : p ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hu : p.minFac ≤ 256 := by
    by_contra! hh
    nlinarith
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hf.pos hu)
  rw [hg,Nat.dvd_one] at hd
  exact hf.ne_one hd
def ValidAt (u j lo p : ℕ) :=
  lo < p ∧ p.Prime ∧ cls p = j ∧ p % 11 = u+1 ∧ 460 ≤ bin p ∧ bin p < 704
def draws (l : List ℕ) := (l.map primeOf).toFinset
theorem check_spec {lo : ℕ} (hc : check u j lo l = true) :
    (∀ p ∈ draws l, ValidAt u j lo p) ∧
    charge l = ∑ p ∈ draws l, E / p * R ^ (bin p-460) := by
  induction l generalizing lo with
  | nil => simp [draws,charge]
  | cons x l ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hl,hv⟩,hc⟩ := hc
    simp only [valid,decide_eq_true_eq] at hv
    obtain ⟨hp,hg,hj,hu,h₁,h₂,ha,hb⟩ := hv
    have hp := large_prime hp (Nat.mod_lt x (by decide)) hg
    have hk := exact_bin hp h₂ ha hb
    obtain ⟨hi,he⟩ := ih hc
    have hnot : primeOf x ∉ draws l :=
      fun h => lt_irrefl _ (hi _ h).1
    rw [show draws (x::l) = insert (primeOf x) (draws l) by simp [draws]]
    refine ⟨?_,by rw [sum_insert hnot,hk,charge,he]⟩
    intro p h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨hl,hp,hj,hu,hk.symm ▸ h₁,hk.symm ▸ h₂⟩
    exact ⟨hl.trans (hi p h).1,(hi p h).2⟩
def claims (u j : ℕ) := draws (tickets certificates u j)
def refund (t u : ℕ) :=
  vec 1 (fun j => if pass t j then charge (tickets certificates u j) else 0) 105
def award (t u : ℕ) := ((range 105).filter (fun j => pass t j)).biUnion (claims u)
lemma ticket_spec (hu : u < 10) (hj : j < 105) :
    (∀ p ∈ claims u j, ValidAt u j 0 p) ∧
    charge (tickets certificates u j) = ∑ p ∈ claims u j, E / p * R ^ (bin p-460) :=
  check_spec (witnesses ⟨u,hu⟩ ⟨j,hj⟩)
lemma award_spec (hu : u < 10) (hp : p ∈ award t u) :
    p.Prime ∧ pass t (cls p) ∧ p % 11 = u+1 ∧ 460 ≤ bin p ∧ bin p < 704 := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  obtain ⟨hj,ht⟩ := mem_filter.mp hj
  obtain ⟨_,hp',he,h⟩ := (ticket_spec hu (mem_range.mp hj)).1 p hp
  exact ⟨hp',he.symm ▸ ht,h⟩
def debit (t u i : ℕ) := ∑ p ∈ group (award t u) 460 i, E / p
theorem refund_eq (t : ℕ) (hu : u < 10) :
    refund t u = vec R (debit t u) (834-460) := by
  have ha : ∀ p ∈ award t u, bin p - 460 ∈ range (834-460) :=
    fun p hp => mem_range.mpr (by have := award_spec hu hp; omega)
  have hb : refund t u = ∑ p ∈ award t u, E / p * R^(bin p-460) := by
    rw [refund,vec_one,←sum_filter,award,sum_biUnion]
    · refine sum_congr rfl (fun j hj => ?_)
      exact (ticket_spec hu (mem_range.mp (mem_filter.mp hj).1)).2
    · intro a ha b hb hn
      have hi := mem_range.mp (mem_filter.mp ha).1
      have hj := mem_range.mp (mem_filter.mp hb).1
      exact disjoint_left.mpr fun p hp hq => hn
        (((ticket_spec hu hi).1 p hp).2.2.1.symm.trans ((ticket_spec hu hj).1 p hq).2.2.1)
  rw [hb,←sum_fiberwise_of_maps_to ha,vec_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [debit,group,sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
def net (t u i : ℕ) := masked t (460+i) - debit t u i
set_option maxHeartbeats 1800000 in
lemma paid_less (hu : u < 10) (hi : i < 834-460)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ bin p = 460+i ∧ pass t (cls p) ∧ p % 11 ≠ u+1) :
    (∑ p ∈ s, 1/(p:ℝ)) * (E:ℝ) + (debit t u i:ℝ) ≤ (masked t (460+i):ℝ) := by
  let A := group (award t u) 460 i
  have ha (p : ℕ) (hp : p ∈ A) :
      p.Prime ∧ bin p=460+i ∧ pass t (cls p) ∧ p % 11=u+1 := by
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨hp,ht,hc,hb',_⟩ := award_spec hu hp
    exact ⟨hp,by omega,ht,hc⟩
  have hd : Disjoint s A := disjoint_left.mpr fun p hp hq =>
    (hs p hp).2.2.2 (ha p hq).2.2.2
  have hb : ∑ p ∈ s ∪ A, 1/(p:ℝ) ≤ (masked t (460+i):ℝ)/E := by
    apply masked_bound (by omega) (by omega)
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨hp,he,ht,_⟩ := hs p h
      rw [←he]
      exact ⟨hp,ht,bin_exp hp⟩
    · obtain ⟨hp,he,ht,_⟩ := ha p h
      rw [←he]
      exact ⟨hp,ht,bin_exp hp⟩
  rw [sum_union hd,le_div_iff₀ E_pos,add_mul] at hb
  refine le_trans (add_le_add le_rfl ?_) hb
  rw [debit,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hv := (ha p hp).1.pos
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self E p
lemma debit_le (hu : u < 10) (hi : i < 834-460) : debit t u i ≤ masked t (460+i) := by
  have he := paid_less (t:=t) hu hi ∅ (by simp)
  simpa using he
theorem after_refund (ht : t < 105) (hu : u < 10) :
    shifted 460 t - refund t u = vec R (net t u) (834-460) ∧
    vec 1 (net t u) (834-460) ≤ 20000000000 := by
  have he := shifted_spec ht (by decide : 256 ≤ 460) (by decide)
  constructor
  · rw [he.1,refund_eq t hu,vec_sum,vec_sum,vec_sum]
    refine Nat.sub_eq_of_eq_add ?_
    rw [←sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [net,←Nat.add_mul,Nat.sub_add_cancel (debit_le hu (mem_range.mp hi))]
  · refine le_trans ?_ he.2
    rw [vec_one,vec_one]
    exact sum_le_sum fun _ _ => Nat.sub_le _ _
end SignedReflection.Reciprocal.Micro.Joint.Eleven
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Eleven
open Finset
variable {t u w j k n : ℕ}
def packet (w t u : ℕ) := (shifted 460 t-refund t u) * vec R (lane32 w) 128
def pool (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Cmp.greatest 512 (f n) (pool f n)
def curve (w t : ℕ) := Cmp.trim 512 (Cmp.peak 512 (pool (packet w t) 10) 5)
theorem packet_limit (hu : u < 10) (ht : t < 105) (w : ℕ) :
    Cmp.Limited 512 limit (packet w t u) := by
  have hs := after_refund ht hu
  have hc := Nat.mul_le_mul hs.2 (win_cap w)
  intro i _
  unfold packet
  rw [hs.1]
  change atN R _ _ ≤ _
  rw [vec_prod (by decide : 0 < R) _ _ _ _ _ (hc.trans_lt (by decide : limit < R))]
  apply le_trans _ hc
  rw [vec_one,vec_one,sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split <;> simp
theorem packet_eq (hu : u < 10) (ht : t < 105)
    (hz : lane32 w 0 = 0) (k : ℕ) :
    Cmp.lane (packet w t u) k =
      ∑ i ∈ range (834-460), net t u i * W w (k-i) := by
  have hs := after_refund ht hu
  have hc := Nat.mul_le_mul hs.2 (win_cap w)
  rw [packet,hs.1,conv_lane _ _ _ _ _ hz (hc.trans_lt (by decide : limit < R))]
  rfl
theorem packet_zero (hu : u < 10) (ht : t < 105)
    (hz : lane32 w 0 = 0) : Cmp.lane (packet w t u) 0 = 0 := by
  rw [packet_eq hu ht hz]
  simp [W,cutoff,hz]
theorem pool_bound (ht : t < 105) (hn : n ≤ 10) (w : ℕ) :
    Cmp.Limited 512 limit (pool (packet w t) n) := by
  induction n with
  | zero => simp [pool,Cmp.Limited,Cmp.lane]
  | succ n ih =>
    have hp := packet_limit (by omega : n < 10) ht w
    have hs := ih (by omega)
    intro i hi
    rw [pool,Cmp.greatest_eq (hp.small (by decide)) (hs.small (by decide)) hi]
    exact max_le (hp _ hi) (hs _ hi)
theorem pool_zero (ht : t < 105) (hn : n ≤ 10) (hz : lane32 w 0 = 0) :
    Cmp.lane (pool (packet w t) n) 0 = 0 := by
  induction n with
  | zero => simp [pool,Cmp.lane]
  | succ n ih =>
    have hp := packet_limit (by omega : n < 10) ht w
    have hs := pool_bound ht (by omega : n ≤ 10) w
    rw [pool,Cmp.greatest_eq (hp.small (by decide)) (hs.small (by decide)) (by decide),
      packet_zero (by omega) ht hz,ih (by omega),max_self]
theorem pool_le (ht : t < 105) (hn : n ≤ 10) (hu : u < n) (hk : k < 512) (w : ℕ) :
    Cmp.lane (packet w t u) k ≤ Cmp.lane (pool (packet w t) n) k := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hp := packet_limit (by omega : n < 10) ht w
    have hs := pool_bound ht (by omega : n ≤ 10) w
    rw [pool,Cmp.greatest_eq (hp.small (by decide)) (hs.small (by decide)) hk]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hu) with h|h
    · rw [h]
      exact le_max_left _ _
    exact (ih (by omega) h).trans (le_max_right _ _)
theorem curve_limit (ht : t < 105) (w : ℕ) :
    Cmp.Limited 512 small (curve w t) :=
  Cmp.trim_le (Cmp.peak_bound (pool_bound ht (le_refl 10) w) (by decide) 5) (by decide)
theorem curve_zero (ht : t < 105) (hz : lane32 w 0 = 0) :
    Cmp.lane (curve w t) 0 = 0 := by
  have h := pool_bound ht (le_refl 10) w
  have hs := (Cmp.peak_bound h (by decide) 5).small (by decide)
  rw [curve,Cmp.trim_eq hs (by decide),
    Cmp.peak_zero h (by decide) (by decide) (pool_zero ht (le_refl 10) hz)]
  decide
theorem curve_spec (hu : u < 10) (ht : t < 105)
    (hz : lane32 w 0 = 0) (hk : k < 512) (hj : j ≤ 5) :
    (∑ i ∈ range (834-460), net t u i * W w (k-j-i)) ≤
      Cmp.lane (curve w t) k * Cmp.unit := by
  rw [← packet_eq hu ht hz]
  by_cases hj' : j ≤ k
  · have h := pool_bound ht (le_refl 10) w
    have hs := (Cmp.peak_bound h (by decide) 5).small (by decide)
    exact (pool_le ht (le_refl 10) hu (by omega : k-j < 512) w).trans
        ((Cmp.peak_lower h (by decide) hk hj hj').trans (Cmp.trim_lo hs hk))
  rw [Nat.sub_eq_zero_of_le (by omega : k ≤ j),packet_zero hu ht hz]
  exact Nat.zero_le _
end SignedReflection.Reciprocal.Micro.Joint.Eleven
end
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Eleven
open Finset
variable {w n H N q r i j k t u : ℕ}
def jointAtom (w t j : ℕ) := stripAt 460 j * Cmp.clip 512 (curve w (turn t j))
theorem term_eq  (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < 512) (t : ℕ) :
    Cmp.lane (jointAtom w t j) k =
      ∑ i ∈ range (834-460), prices 460 j i * Cmp.lane (curve w (turn t j)) (k-i) := by
  let x := curve w (turn t j)
  have hx : Cmp.Limited 512 small x := curve_limit (turn_lt _ _) w
  have ha : vec 1 (Cmp.lane x) 512 ≤ 512 * small := by
    rw [vec_one]
    exact (sum_le_sum (s:=range 512) (fun i hi => hx i (mem_range.mp hi))).trans
      (by simp)
  have hb := Nat.mul_le_mul (funds (by decide : 256 ≤ 460) (by decide) hj) ha
  rw [jointAtom,stripAt,clipped,conv_lane _ _ _ _ _ (curve_zero (turn_lt _ _) hz)
    (hb.trans_lt (by decide : 20000000000 * (512 * small) < R))]
  exact sum_congr rfl fun i _ => by rw [cutoff,ite_eq_left (by omega)]
theorem atom_bound  (hj : j < 105)
    (hz : lane32 w 0 = 0) (hk : k < 512) (t : ℕ) :
    Cmp.lane (jointAtom w t j) k ≤ singleCap := by
  rw [term_eq hj hz hk]
  refine le_trans ?_ (Nat.mul_le_mul_right small (funds (by decide : 256 ≤ 460) (by decide) hj))
  rw [vec_one,sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _
    (curve_limit (turn_lt _ _) w _ (by omega))
def joint (w t : ℕ) := vec 1 (jointAtom w t) 105
theorem joint_eq
    (hz : lane32 w 0 = 0) (hk : k < 512) (t : ℕ) :
    Cmp.lane (joint w t) k =
      ∑ j ∈ range 105, ∑ i ∈ range (834-460),
        prices 460 j i * Cmp.lane (curve w (turn t j)) (k-i) := by
  rw [joint,(lane_sum (fun _ hj _ hi => atom_bound hj hz hi t) le_rfl hk).1]
  exact sum_congr rfl fun _ hj => term_eq (mem_range.mp hj) hz hk t
theorem joint_cap
    (hz : lane32 w 0 = 0) (hk : k < 512) (t : ℕ) :
    Cmp.lane (joint w t) k * 15 < Cmp.guard :=
  (Nat.mul_le_mul_right 15 (lane_sum
    (f:=jointAtom w t) (fun _ hj _ hi => atom_bound hj hz hi t) le_rfl hk).2).trans_lt
    (by decide)
structure Sieve (w n H : ℕ) : Prop where
  len : n ≤ 512
  zero : lane32 w 0 = 0
  cap : vec 1 (atN R H) n * 48 < Cmp.guard
  bound : ∀ t : Fin 105, Cmp.below n (joint w t.val * 15) (H * score t.val) = true
theorem Sieve.spec (h : Sieve w n H) (ht : t < 105) (hk : k < n) :
    Cmp.lane (joint w t) k * 15 ≤ atN R H k * score t := by
  have hp : ∀ i < n, Cmp.lane (joint w t) i * 15 < Cmp.guard :=
    fun _ hi => joint_cap h.zero (hi.trans_le h.len) t
  have hs : ∀ i < n, Cmp.lane H i * score t < Cmp.guard := fun _ hi =>
    (Nat.mul_le_mul (sum_cap (atN R H) hi) (score_range t).2).trans_lt h.cap
  have hx : Cmp.Small n (joint w t * 15) := by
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
theorem Sieve.outer (h : Sieve w n H) (ht : t < 105) (hk : k < n) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime ∧ 460 ≤ bin r ∧ bin r < 834) :
    (∑ r ∈ s, 1/(r:ℝ) * (Cmp.lane (curve w (turn t (cls r))) (k-(bin r-460)):ℝ)) ≤
      1/(E:ℝ) * ((score t:ℝ)/15 * atN R H k) := by
  have he := h.spec ht hk
  have hc : (Cmp.lane (joint w t) k:ℝ) * 15 ≤ (atN R H k:ℝ) * score t := by
    exact_mod_cast he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (Cmp.lane (joint w t) k:ℝ) ≤ (score t:ℝ)/15 * atN R H k by linarith only [hc])
    (by positivity : (0:ℝ) ≤ 1/(E:ℝ)))
  rw [joint_eq h.zero (hk.trans_le h.len),Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range 105) (g:=cls)
      (fun r _ => mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 105)))]
  refine sum_le_sum fun j hj => ?_
  let A := s.filter fun r => cls r = j
  have hA (r : ℕ) (hr : r ∈ A) := hs r (mem_filter.mp hr).1
  have hm : ∀ r ∈ A, bin r-460 ∈ range (834-460) :=
    fun r hr => mem_range.mpr (by have := hA r hr; omega)
  rw [Nat.cast_sum,mul_sum,
    ←sum_fiberwise_of_maps_to (t:=range (834-460)) (g:=fun r => bin r-460) hm]
  refine sum_le_sum fun i hi => ?_
  let U := A.filter fun r => bin r-460=i
  have hu (r : ℕ) (hr : r ∈ U) : r.Prime ∧ cls r = j ∧ bin r=460+i := by
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    exact ⟨(hA r hr).1,(mem_filter.mp hr).2,by have := hA r hr; omega⟩
  have hb : ∑ r ∈ U, 1/(r:ℝ) ≤ (prices 460 j i:ℝ)/E := by
    apply box_band (by omega) (by have := mem_range.mp hi; omega)
    intro r hr
    obtain ⟨hp,he,hb⟩ := hu r hr
    rw [←hb]
    exact ⟨hp,he,bin_exp hp⟩
  rw [Nat.cast_mul,←mul_assoc,one_div,inv_mul_eq_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [(hu r hr).2.1,(mem_filter.mp hr).2]
theorem Sieve.inner (hu' : u < 10) (h : Sieve w n H) (ht : t < 105) (hk : k < 512) (hj : j ≤ 5)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 460 ≤ bin p ∧ bin p < 834 ∧ pass t (cls p) ∧ p % 11 ≠ u+1) :
    (∑ p ∈ s, 1/(p:ℝ) * (W w (k-j-(bin p-460)):ℝ)) ≤
      (Cmp.unit:ℝ) / E * Cmp.lane (curve w t) k := by
  have he := curve_spec hu' ht h.zero hk hj
  have hg : (∑ i ∈ range (834-460), (net t u i:ℝ) * W w (k-j-i)) ≤
      (Cmp.lane (curve w t) k:ℝ) * Cmp.unit := by exact_mod_cast he
  have hp := E_pos
  rw [div_mul_eq_mul_div,mul_comm (Cmp.unit:ℝ)]
  refine le_trans ?_ (div_le_div_of_nonneg_right hg hp.le)
  rw [sum_div,←sum_fiberwise_of_maps_to (t:=range (834-460)) (g:=fun p => bin p-460)
    (fun p h => mem_range.mpr (by have := hs p h; omega))]
  refine sum_le_sum fun i hi => ?_
  let U := group s 460 i
  have hu (p : ℕ) (hp : p ∈ U) : p.Prime ∧ bin p = 460+i ∧ pass t (cls p) ∧ p % 11 ≠ u+1 := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hy,-,hp'⟩ := hs p hp
    exact ⟨hp,by omega,hp'⟩
  have hb : ∑ p ∈ U, 1/(p:ℝ) ≤ (net t u i:ℝ)/E := by
    have he := paid_less hu' (mem_range.mp hi) U hu
    rw [le_div_iff₀ E_pos,net,Nat.cast_sub (debit_le hu' (mem_range.mp hi))]
    linarith only [he]
  rw [←div_mul_eq_mul_div]
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  rw [sum_mul]
  exact sum_le_sum fun p hp => by rw [(mem_filter.mp hp).2]
end SignedReflection.Reciprocal.Micro.Joint.Eleven
end
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row845 : ℕ := (Fold.box 19 0x62432fa4898a09cbf05623b6e899df48cba2046237d53cc91df74c00a7d4490bf1a19254c01374156c4bf6180cba1ae7d0faa0a3dacb254eef8f314a0c7a3bc13e816596a6d6965f469358f5623d11e1d5891f35ae497e4ac4a6965ba3a088861152ff71ac7fa83a1861ccfa3de18da35a75)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band845 : Band 845 row845 :=
  ShortMask.certified (n:=542055) (m:=550593) (by decide +kernel)
def row846 : ℕ := (Fold.box 19 0x6983ae4b05c993c212560d9107ba9ca5460d7583f3d3c87182bf4668569732e4c658397420318423cf6819a65ab9453724169e8815fbf3945160c74e4ee18295b4c8560ceec1a6a0fc33d9369e4ead34f633ab41f567b3352b255837134d4e83f5b07ee1c9dfb4c7083f5ad30b9c9464f55b)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band846 : Band 846 row846 :=
  ShortMask.certified (n:=550591) (m:=559263) (by decide +kernel)
def row847 : ℕ := (Fold.box 19 0x81eaaad569157033ea47973703a49e5d0bcb1b9385abecce6efdb40677910ef25a606dc2fb1681f732648dc2d6b4029680631504e2b1040f998ab26e15c95a583c94067e2abeac55ae3ce03a4de193809de46e3ca4fa4db7266597d9f4550a795a114df97db2ab68279446e148de4723c9d5)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band847 : Band 847 row847 :=
  ShortMask.certified (n:=559261) (m:=568071) (by decide +kernel)
def row848 : ℕ := (Fold.box 19 0x7774eef35dffef2ee575db64ffbde88093fef35558cee83599afd0f2b884e2eeb9dfedeb326091198bb866000dc43ca7ffa721f69dd8eaee9e7781adda2e442ca667290f7affdde43f4aa98ba215f21c15559450f4377722eebc1dd7f3763a886cb1134dbbc6444105df56aae5e22713ffb1)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band848 : Band 848 row848 :=
  ShortMask.certified (n:=568069) (m:=577015) (by decide +kernel)
def row849 : ℕ := (Fold.box 19 0x6d0a2a7a861961c334964dcf0c965b41bbefe0861dcda78db420b68f35c5c8eb2f61a35bac5a96fe11d2e1d65d3abd79fa813f41e3b8d3ee598ea66da22d2e17325b07df1aeb2c5d65fc76e95c6f92e815d6bab6a175c40cead75f7e1b25a675a68fbe55f74b368cf867b92e52d937dbeeae)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band849 : Band 849 row849 :=
  ShortMask.certified (n:=577015) (m:=586103) (by decide +kernel)
def row850 : ℕ := (Fold.box 19 0x6b811191a5ae48c235f8433c841b9cead4e89973a70d73b98c3039eb88ce1ef816a3223be0526b79ce753e52dcbdf1d631e6c65cd4af535b2d73a78f80761103b5c7894ec7085ae10a0be1da631cb6bd09efa8be08d632d8f7c49ce76ca5714a5f4f7a19cf12c22ef8c7fb088c273973df3f)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band850 : Band 850 row850 :=
  ShortMask.certified (n:=586101) (m:=595333) (by decide +kernel)
def row851 : ℕ := (Fold.box 19 0x69ae314cf66a363d0009a708c354de87cacddc71bd4e3b51a70ab4ed271f0b15026292a34ccca2ced14939a77ac114c927ceb2ef58700bcf8869db8d3a05c7bcbcf7d61bdae3c2966a02ccac71f72c3241a756410fa71ec925141c805cd5a979f2ab2e4a49f8bd00169c84f3fc1a75fc1310)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band851 : Band 851 row851 :=
  ShortMask.certified (n:=595331) (m:=604707) (by decide +kernel)
def row852 : ℕ := (Fold.box 19 0x88508e0a6d80cb3c0fd6026950899c0583813180484d04460043c40f67043d0072dbfd9341ad885f5106d5e0e04011a602cec06124127480ca781bcc067dc029d422b8044720a8680eaac15b70326f04b65fce402512008f0034d403bc01c880360e0619e0b4c40b798444e0275a0aa382a7)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band852 : Band 852 row852 :=
  ShortMask.certified (n:=604707) (m:=614231) (by decide +kernel)
def row853 : ℕ := (Fold.box 19 0x764fcec941f8b5b73eb8df12eca8df920ab4b846e7d2c07e18dc3f2ea8df26dce49f86aceea796158dd251b98c430c56664efc619f90aaf464668152c0b5d91d2f69e6e790fc72599d1b736c7e3beec7295b254704776274bd529b9563f0936e9ed1bb5d9ae5c7010668ef0c44dd8f8af5d6)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band853 : Band 853 row853 :=
  ShortMask.certified (n:=614229) (m:=623903) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row880 : ℕ := (Fold.box 19 0x813c30cb9dc7ca4344e8b98b02c99b2db3b79a76ed2d95bd744540b0671c36edf71891fb3bb2816b0af831895c3125962487179359e1da951081525029915fce2e91f8bb990ccc99d6c2bfee5cfeaafe11db93c0b9f86a94c4755b2e5bb7387c31f2177189ab364cc676f10d275c747433e6)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band880 : Band 880 row880 :=
  ShortMask.certified (n:=936587) (m:=951339) (by decide +kernel)
def row881 : ℕ := (Fold.box 19 0x60ccafe8d9321eb56d060af4fe449e943c22f3754eac19e5c008b2e81751d4b7365fd67b2f76751b8e064dd4bfb57fa7011ae048dc00f356606aeb8d604d97ba473c68986512cc9ab8db80cb7a36cf4b6dbf793fa7570194d5c819789b573284440d5ce9d476bd1437008108971e94b422fd)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band881 : Band 881 row881 :=
  ShortMask.certified (n:=951337) (m:=966319) (by decide +kernel)
def row882 : ℕ := (Fold.box 19 0x78590fa706097648b848252ec8a2e1d04b734f695e0b47b59072322cc55218beb5de1a1c64ca5a5aac85d5f554b4a6c69464e69e9a505349e45546b0ec1e45ac2a9e664364dc9be091643bab7353304ea5e199b9bb369586fb0da1d99af9fd6e39cfaaedcd3839a70734e2e6c15ccda3728e)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band882 : Band 882 row882 :=
  ShortMask.certified (n:=966317) (m:=981537) (by decide +kernel)
def row883 : ℕ := (Fold.box 19 0x62c96f6ef9d98cbb447766a6cf415769bbb395853ecd9141edc6aee23765e70a8017724277e176882f6d499ee8bb36c9421cd99e5c6382edd385390cf79dedd0ac6106c804bba86290c2c6367b5510a72dd9e12c6ca765f4cf62db2d247a1a67aa0cee6a017e33d7c7b6eed9211c60238d2f)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band883 : Band 883 row883 :=
  ShortMask.certified (n:=981535) (m:=996993) (by decide +kernel)
def row884 : ℕ := (Fold.box 19 0x6ade2e9211abc64199a96958e9335d2aaba424528e0f34ed98413575c797cf1028598eacdb835c786cc289980abf32f61144cc28a206a358477e434f2b3a208ebf36f6af96f31d60cce3f26e8806ee95bdd283418f574b02cc38dabd448e81a03470682e1fe83a4df74768a53b2339b2e369)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band884 : Band 884 row884 :=
  ShortMask.certified (n:=996991) (m:=1012695) (by decide +kernel)
def row885 : ℕ := (Fold.box 19 0x860a4dc18276bc2fd7d8112ef8b89b83c2fca2644ecdbf19de2ab23435af46c8e211f66b707869557156bddeb44a3056456cdc66db8403bc818ab30c8de204e54572a77aa2d29463e263229d77796c902558f32fda177880ef5ed924e407f55ae12f8fe9b825c7da285e1ed28b1b7b24563d)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band885 : Band 885 row885 :=
  ShortMask.certified (n:=1012691) (m:=1028641) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row891 : ℕ := (Fold.box 19 0x713a8c8135b393b20ee82ccd1f80a1c3d3ad028b678bf77db3c9c38c282a38fcc1d7f0eb2228640f6bfbfda2043f23b641e6bfaa1c56e3ac2464446d9bb9b33fb67c17155f1f98d90ed321c375886eb58db3ce32071713f6d9a69a1dabad3379d72f3eee2da23677f86fc11fbed9187b8a45)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band891 : Band 891 row891 :=
  ShortMask.certified (n:=1112227) (m:=1129743) (by decide +kernel)
def row892 : ℕ := (Fold.box 19 0x7c714f8d0dac76429107c6bedf12202eb4265d80b52efea9797c4282e62ae309dda02dd3e2a17c596f04218a26405bf73e62df119e02435acc781e4d68bdcf534277d80b32d646d8a9e48f846f5f6df1d202a8bc0bb66ef6efc61790c3bfd455cfcbc965acc8b151362994bcbd1570abc020)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band892 : Band 892 row892 :=
  ShortMask.certified (n:=1129741) (m:=1147533) (by decide +kernel)
def row893 : ℕ := (Fold.box 19 0x6da5edb3cdb721bb2cf761bacad29950bbd34c72022ec29540b5b4cd77a4790e2d1b75fc383b7ea6b0e5b5a62bbd3727651105b25c7cbb2a678b4a527bf1fa6d38fc5656c0ca8aa1c093f5a2765a4db565fafdc174169760fd5a9e9a532b537649b167c9a655c16eb69840f4e362d21b07f7)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band893 : Band 893 row893 :=
  ShortMask.certified (n:=1147533) (m:=1165605) (by decide +kernel)
def row894 : ℕ := (Fold.box 19 0x6c054d7eb9f2bfc498e63d2af9571d212bc3a97cc6cc776a13adadbda74572e8d6dc0de406ca7461d01b9a248031e726c114f937e0340c06d06c2a6ae8296d7bba2e880b5ae059d8f30be511573fcf1029e223b605367ec6d82f1e1f1c6b4c80d10f105a146fb81d989508d8675e21ebe5bf)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band894 : Band 894 row894 :=
  ShortMask.certified (n:=1165603) (m:=1183959) (by decide +kernel)
def row895 : ℕ := (Fold.box 19 0x7ac72dcf59db062f1b986fb8ed55a2cd63742b6e812fd8b5caccbf7bc76ad4e4fd1cb043731e7ee0d059e9eadcb53b96257af57b568383114a622d6d5195eb38b94ee72a9eed4f546f541708830850e17dca70b73776e978d4cb61ca7b32e77ac4edcf25fb17bb50a6a5b705aa5ca3f3f7a1)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band895 : Band 895 row895 :=
  ShortMask.certified (n:=1183959) (m:=1202605) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row906 : ℕ := (Fold.box 19 0x60748ceab98f85b724b7f788ac4b5d4973fc7182e8ce3779ab8431f007f8b6ced719d25c50016ab04f80022713bdf537c128ea549f0beba9a978966d5d35d524b8eb663f1cdc561ab5d3e0406754cf1401c663b04af82facd5aea0bd2b8d5286806d5769fdc03df9f7c0ccf8105f073ba9ba)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band906 : Band 906 row906 :=
  ShortMask.certified (n:=1405985) (m:=1428127) (by decide +kernel)
def row907 : ℕ := (Fold.box 19 0x84600f406d6e443ec2c80d6ab076de834b9aa476d17166f239f4bd1606c986d2629b25bb7fdf6c9cf01f897ba32f85d6c9b8d26d1f61cbd15a8b1e0b095df67cb9b6170010cb865bfdeb2dd073670f44321e75c3d118b21efaee5dac3b642191d1efb371bfce458cb734cd0865a0350b130d)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band907 : Band 907 row907 :=
  ShortMask.certified (n:=1428127) (m:=1450617) (by decide +kernel)
def row908 : ℕ := (Fold.box 19 0x56e1af73edab5b3c1c06790cf07fdee983f6f6931290b31582ec3f75793066ad9a5c673b059988f48e32d5e151ba7f688fdecf149b8ceba7626acb8cf09e591c3dbff78420cf019ab8a3f71a6e5acf05dd9e01c47aa7844cf7065c64fc2ccb85aa4adddd9098b06ef6448ae3219c6193c239)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band908 : Band 908 row908 :=
  ShortMask.certified (n:=1450617) (m:=1473461) (by decide +kernel)
def row909 : ℕ := (Fold.box 19 0x7cf38ec83a01343e6e25f5e50715df3b6c1ce479b96d2729b1afbcd2b73166f34cdd9823b31269378d9225bf4dbcd935c250f9ece0dd2b49b78a0a2f9fd9bf30c368e694c8d2705d979aac6a799fadf8621b4bb97f7799fb008aa00dac020d69444f32e1bf6eb7db179b96ec6ba0e0340133)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band909 : Band 909 row909 :=
  ShortMask.certified (n:=1473461) (m:=1496665) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row923 : ℕ := (Fold.box 19 0x7c32102f4a455d38cb97c288c8fd9e62f3784071a0cddd71c6a740b977436addc999187337977195f0d9f1fb2fbcbf26477ce86e205e4b38166ee44edd69e6093626c798f11d41dc66abcbf669a24edd5ddb9944ae574282e8a99b1223b7306466f082c5e633420aa76d92ddf79db9fc0bb1)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band923 : Band 923 row923 :=
  ShortMask.certified (n:=1833751) (m:=1862629) (by decide +kernel)
def row924 : ℕ := (Fold.box 19 0x7a4cadfd65fdfbbbd5f7cecadfdc1f36d3e6a67cd34f9919e905393726aa3b190a1aa9bbfc3089e62dfb25de983407887552eef75de5f355a77a4d8d04c9b537411215b124fee61d48a3bda67ce66c06dde8c13d1677f814f9a961d02bd1a47f5b4ef3a9e8e0b7ea16fe5f096ca12a5b7eeb)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band924 : Band 924 row924 :=
  ShortMask.certified (n:=1862627) (m:=1891963) (by decide +kernel)
def row925 : ℕ := (Fold.box 19 0x75bf2c2861c2a0c00986902cf0b61cc9e35ba1732a0ccaa9d6c7bd7b46b7fb0056dc29dc00b37aeb0ebadd853f452a175cb8f5c0e148e47be58f62b0a715ae153aeae8539af5cfdadc7b337970bb6e1611f5f443d2370bf0f0ec5cd1f39a118cd82f0a65f5ee385ac68f43001d1d78fb85c4)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band925 : Band 925 row925 :=
  ShortMask.certified (n:=1891959) (m:=1921757) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row932 : ℕ := (Fold.box 19 0x708fcfc911efd0b4c3b7e462d2ede1442bf23c6be2ee5995e71db3a8aa0b9ad375dc1a7b710f89bd8fc88db9403bafc8524ae1081e6d9b716682df2e0cfdb8ad33ad88e50ee103de6ccba7e664ff6f807df8ea3dfa464fdeeebb61ddab5ee28c06aeea49e6783f268775fef7ce9a62bb9604)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band932 : Band 932 row932 :=
  ShortMask.certified (n:=2110635) (m:=2143879) (by decide +kernel)
def row933 : ℕ := (Fold.box 19 0x63882bdc9596fdbbdc977c44cb885d64a484fc8318ae20e5df40bf44a67ea4e673dbb003520a80d38cb6e5fa37bd04077bcce6a41dee8b761a80d92f4236157b376547e86cfceea2743375e1855cae2055df043f5447c45af41ea2774b888f77b0ef3ea60c693e1ea7a10efd37de804be2f1)
set_option maxRecDepth 110000 in
set_option maxHeartbeats 180000000 in
theorem band933 : Band 933 row933 :=
  ShortMask.certified (n:=2143873) (m:=2177639) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row946 : ℕ := (Fold.box 18 0xd248f2b76dd6272b85e4d12f0f3caf8b844dbfe733a4cd234757caec2473a70cb0a7dc22d6273eb4af73fbeb9ec36beff5ad9b3ed2f0bc2c76799c36ffb05ed62cfbf81e4a73a23ad5fdbcdd4d985f495fdd55f9313e8763a1c2ad58b577ac756bcdc9e4eab4914e0fd37453)
set_option maxRecDepth 112000 in
set_option maxHeartbeats 360000000 in
theorem band946 : Band 946 row946 :=
  Pure.certified (n:=2626729) (m:=2668095) (by decide +kernel)
def row947 : ℕ := (Fold.box 18 0xe4da7beb5d645f7621c08fb7653d9ca78579d6473594dd9dfb01ccd9df3593cec2caf367dd7db75f1cb79f6837b914f7624d2b5701d3e4bbbf977d2b86f33ac41739306c7bc7845ccef1b1ee8c08672ce3e88b38453f38336772cf27b2d33d645f1f1be87fb3c24fa937b016)
set_option maxRecDepth 112000 in
set_option maxHeartbeats 360000000 in
theorem band947 : Band 947 row947 :=
  Pure.certified (n:=2668093) (m:=2710111) (by decide +kernel)
def row948 : ℕ := (Fold.box 19 0x62596c48f997cb385b56b482d3065a615376d970a78c4b35bb8c3775d6b2f2ddb459e8db76be697d8ddbe9bb2435a086eda8cf6757ab9422ee5cf36d68256cd03128c743a8cbc19d806b93166b4c2dde0d65d93ccba5cededa0edfbb9b68ab70980d68f1ad65b59f2697d0c49693abdb126c)
set_option maxRecDepth 112000 in
set_option maxHeartbeats 360000000 in
theorem band948 : Band 948 row948 :=
  Pure.certified (n:=2710109) (m:=2752789) (by decide +kernel)
def row949 : ℕ := (Fold.box 18 0xd6d9f30b7d33eeced7c52632230dda7776e0e83cb30c9ef4d3a1b3cc3039325be06f3e65c897730f1ac6ffd954e86a330cec1a377778ddca330b4ddccb4c79fd66714e2da1e73113cfbe73eb3ef6a7a1aee17233f10b703f22f1ddbc74dd9ddbf33104cfc7f5a95e86bb4ce2)
set_option maxRecDepth 112000 in
set_option maxHeartbeats 360000000 in
theorem band949 : Band 949 row949 :=
  Pure.certified (n:=2752787) (m:=2796139) (by decide +kernel)
def row950 : ℕ := (Fold.box 19 0x740f8ef27191ebbbc566b7e6d6d01c9a7b246b5f60ecc6b5991bbbc756b6ace4d49b4b3ba15d67f42e163191fc2c368740fef2addbb96b85a975d20ef2dda6963851a647d2da615c2a8b40096d2f0ddc29619e34dfc741b8e13a9ebdf2de5369b4ef5efd9903b929675c6711c058b6ab692f)
set_option maxRecDepth 112000 in
set_option maxHeartbeats 360000000 in
theorem band950 : Band 950 row950 :=
  Pure.certified (n:=2796137) (m:=2840171) (by decide +kernel)
def row951 : ℕ := (Fold.box 18 0xda5e2fc20d38934e78e13bf6997fc5cbbbc4e80534dc0c27535c89ccb9b68c9e804377bed700b327ac5e4b40c8da66eaabad01977738bbb9b3317b857b24d3c920f40efddb6fc950d37b309c6d6dcf5b9fd3993a0a2d6f8b84f2da5f332a7c95c369f0cca2e8f1bda6e72502)
set_option maxRecDepth 112000 in
set_option maxHeartbeats 360000000 in
theorem band951 : Band 951 row951 :=
  Pure.certified (n:=2840171) (m:=2884897) (by decide +kernel)
def row952 : ℕ := (Fold.box 19 0x70928e1081b48e376c37734cddb614fdc333c66819cc2e1d931e369cf5fc5ab204d92cc325ae68228da6f1ea75afdf06ed44f1f717f253b9f664cbad3819c21635bc2681eae7bc985cab850455ae8da361add93698c72412c63cdc224b26546d31eee4e6196d2f04f666faeb47599b6b265c)
set_option maxRecDepth 112000 in
set_option maxHeartbeats 360000000 in
theorem band952 : Band 952 row952 :=
  Pure.certified (n:=2884897) (m:=2930329) (by decide +kernel)
def row953 : ℕ := (Fold.box 19 0x6d268dd7a5a725b345e69c32d70c1bb04b76535e3fec9bd21e71bab22706e2da43da756b76127077cc3009c86fb9d9a69d2ad6da993a7376dc6d2b6b5b2dadf6b833d633f8d38bda775ad8155fd86d3a71ae2aaff916841cda4615e94b27397719ac2f6d9a7c2ff1e6819cd7149c828b4121)
set_option maxRecDepth 112000 in
set_option maxHeartbeats 360000000 in
theorem band953 : Band 953 row953 :=
  Pure.certified (n:=2930327) (m:=2976475) (by decide +kernel)
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row990 : ℕ := (Fold.box 18 0xd1a175d0ad37b31283cde439facbd28fa7c6c4b2337aecc06b5cc5ebabb7a63e9cfb3ed4cc202fc25e27937ab6d90e76444c86cf2921deafb3799d1d4746c8cc15eed77e080f28e5c2c46fc6ecdccb37bdd92ef645ecddbb303fd1a8f37d8bef277345cdfc73edcc4baf55aa)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band990 : Band 990 row990 := by
  apply Pure.certified (n:=5223873) (m:=5306139)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 5239873 (Fold.box 16 0x955ab3389ccc866a9560a4517007e7819cd9baa6866b9557abc9a44bb3357ef695627efaa459e78b95609563c233a44bd88f955ed125babd9cd6abc89cd7abcb955ba44686759ccac99595608ddc9ccab3409cd9866f9cd6abc29cd1abc1b33e) 2011260 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5255873 (Fold.box 17 0x9168d79babcb91b5da04e5f115fafda1a798df5208636b3408fb6add79c2e98d3914b2f048b2f078d4fc5a7c453e228187409bb2ff5204325794f98a40ac500eae053943916c4a94227c54f73c95355bce72313924ab84ce4f5fb2565e5a7c94e496bce36d61) 4060261 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5271873 (Fold.box 18 0x7e8461f6878fe1beab7367e1f8d665726a0775465e3fd71845eb479129209298f4b1cd7475511afd789c721f9c7ad9a01ae772a5f2bc86081c6498ba4a108b78fd599a287dadcdbc6dd41b753683b5fa2587ebe26c66dd09e3d979045eb6260cb21f817cbadafe0754da01d8) 6051668 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5287873 (Fold.box 18 0xaae96ac01a38b668e6968fed12a90e630cd29c22a61ca9fc3aa44cbd90686f1bd8d28ddb9fe021ed4bd96e9d6aa91b69d119fdca9595aebba5a50aecba8e5e9dfd62d9fb08e261c292d3e4b5394a327f53acecea4919a39e70719fe0686d18217ab381a393277b09c26e95db) 7985969 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5303873 (Fold.box 18 0xc86cb46f1cc1d6f50dca3578234bb517a068b9a572195c4a8f4e09e62574e31e27271a01c1142ed6adeca755e1d1b0b5589c86cf21c4d751b0b69cc4e32954c10a2d75edafb31a2abb66ef511c66f321a4d1d173f8ac85570b6ccdfa321c0bb43b5d2dca4db377fc10c346ee) 10003184 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row991 : ℕ := (Fold.box 18 0xc727b1c2ef691b4856d782f7b55d954b5703bc31323d1bc20b4140d223f56a6c39630dc2bc0f34f66dcfdb4f7ed94c74804e25ef063acab830db8be01740f6d02d33980ce65fa761bfd1f1506d02bf2ae4e0a837426d7903396ed96773980d20734f64e9d334163b867f5696)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band991 : Band 991 row991 := by
  apply Pure.certified (n:=5306137) (m:=5389699)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 5322137 (Fold.box 16 0x9a668458b07b9a68a915b7cb9313bf238bb48bb29a63a921b0739a6bcddda1b97cf89a6b9a6e930c93178bb284579a6e9a6ca1c975a7a91eb07c930f8bafc685a91475a59a67845a845db7d0a91aa1bfbf27a1c08bbb8bafa922bf337d07930e) 1923700 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5338137 (Fold.box 17 0xa52bcee5ade2b4305a17b5645a94a74a73a17ccee723ca151bebed647972cf9d2cfb7577d0c22c0bb42f38f374d13a94810fb79dda4d1823c874309968ad0c1e689551d0968345ba210b542f4b777d81b2a3694302b3e350c025a11344cbb375d9d9d5ed42fa) 3926040 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5354137 (Fold.box 18 0x7722dc66c9469df9b67ac45f9e57c9d1dca373761e3b86fc5a0121804e9eaf77e7f5bf2264c21dc837e755eb0b6fcf1b7e477191934b6c28da95471999e3ce771e5c69078ebe2d1971a21cda771985d51f82191f9eb80491b7ea7e7d5dc747ac5deb0487a15fa0b62ee5dc71) 5883128 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5370137 (Fold.box 18 0x9d63a498fbaaa6a151a4ad692f5a10baa8b4926d6757f8ebe29a26a4bd2928d9801e5f788ea8e7584a687a92a8a677e83f2a2d2e2c5197e2a49a89f25e8b659443666e2a2d2ae348943ee6df6a66a65845abfeea188a2e5a6e13a2eca5f95a105a8b51b186e9312892e26e2b) 7832519 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5386137 (Fold.box 18 0xc1b76f0aae9e0f2413ce7235713ce7434883b4f070e10b13fb3a00c912f39a3b8b56f800b4ceb23e3d3ecf327ccc9b31c80d5adee1f8be06ee233b4f0f1572bfdbf0dfdcac5b919fb4f0eff45cabb6ff61d3f774fe4d04fb23add226b23bfc726b2b23e29272462b4c7b3255) 9824414 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row992 : ℕ := (Fold.box 18 0xb93976605db5df835dcedc3171bc7a8f2599ced0b6602d28336635d99277be5c05432cf6cedfb5f01dee73747fc7a7b08ded0b57427dd2873173ae27bf3af1c99176db0c79773b5dd60476666c21d3504eccf3f426dcb1c3747ed264b0faad7c67349fcec4b1036d266f0ff3)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band992 : Band 992 row992 := by
  apply Pure.certified (n:=5389697) (m:=5474573)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 5405697 (Fold.box 16 0x9f3690bf980acab3adbc7b14a6808986adbf7b0cb4fe9f3ea67da6857b11adc3a680a67590cb7b1a9f47c363a6899f46b4fb82557b01824bc375980897fa9806bc2c98068988898290c6a6808248898ea67c82549f4cadc69f459807980b73cc) 1901358 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5421697 (Fold.box 17 0x8954d14d299097f27a2a942d8e8a9321128d034843aefc153aea63ed4efe16cb4c8f9f08cdb2a426b36c19f0a4a1bae13d454ba64a4a142252d210ebf8a56b9650ab53ae9b6ed14e9fa1b12a19b615151e08572f91a2a1c4ab250e98d7d8cfc4f8227c0b20ff) 3850648 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5437697 (Fold.box 18 0x68a61cdf07383207e578e95b0ed7ab1dcdcd75469f1bc83bf1f1f978e75c6e3633b9dc727ab3dd51e7549dd51b7ab299b8d81ed5ead185869d5027a9d9bf658028215fc71a91dc657ab21f920633edb0f76c459d53b6a6d1dc447ab11776f7aaf607da6e111cdf97e48dbf4d) 5792396 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5453697 (Fold.box 18 0x901c25d71a225a9e90a3f4e6b7e9764e6baaa21ee96b5a2406731d9cc76a54f8e46a4f49a5c167300a220e887d9763e4ef6a798264caa967e5d5bb06da4ee8a23c2a5789751a8169a3f469e2588ea26b829752264bf974469df99764231f5a05b688fd9aea6564e9afb26b7b) 7724691 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5469697 (Fold.box 18 0xae8333409d270f3bf7c25d6fa8cb797efac1c41b31050c604f25f2cedcf582fb20caecb1c7bbf2d04cd0cf3b5dbcf22de09c5fef095ecd2c6cfd2d7c63173ec0a4f42d9bb18717aac985749d6b3d4f08e9beacf094ec066349a6c7aeee4d2c97e710ecc5d6eec85c5e82f364) 9653231 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row993 : ℕ := (Fold.box 18 0xd9ba758bfcd6532756d64cf83bec80ff756fcb9c74384d9cd32e9dc9e1f3554cb9775927cb9634aa2db626e08cc9ce7278dc643f205cc1042e02ce0c8766e5c9caf6708cba9791ace0ac73cc4c488311c2dd68f3c39d2ae73c73cf2a2ee83b81df6e2ecd5976e55b819f03ec)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band993 : Band 993 row993 := by
  apply Pure.certified (n:=5474573) (m:=5560785)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 5490573 (Fold.box 16 0x9ccca3ebc78a9cc8c785d5c89ccfa3e68e88804c9ccda3f0a3e78e8895a79cc28e899cce8e818e8e791f876f8e8aa3e395ad8e8dab069cc68765876aa3e9b2357203ab12876b7920b22e8e8a9cd7876ac78f80476ae9a3e895bbc07679228e89) 1882852 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5506573 (Fold.box 17 0x9c8acabce72673918aacfde50255d56ad89c87c8f0eab15392fa01e4c7ea722f558691e4d010a1cd11cb098edce47e478740458ad0c01067243474f9567d39a2ab135cc598ee5013e805f1566c73f472c67253158ca3ba41d2e0e915cac91ec573261cbf1594) 3825721 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5522573 (Fold.box 18 0x77051c6da71b81cde57a99e2a676fee606be753d1bfa881a99e34071b6dc6c3753c9ff9771b0dd5156fe29b17271ab1f15b670e1c6e06fec5719c7a909ea456e1f5d50b7a931f8ac6fe49dc336fec58ddb83811aa5e71b8db87d738397fc16a8f1d526753edf8ad6540db177) 5674062 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5538573 (Fold.box 18 0x9fa6e70649c1b24d17a885aa98f9503ab753988f6775baa47a697c9fa364cf69505eb03596c72543f9a46214599885e69739172669639889dfee39fa7a77879a472a1e09c212be799a476708f950263e79ade465afb96d067e55918d63e7c8a5ba8cdd95082942086d0e45d9) 7591131 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5554573 (Fold.box 18 0xc9e8f0b66c1176ef1bcd83f366cb67c74439bf4f2fd37cbbdafd66c2da7041fbd87727f4bbc4b0455c80d2a84ebbbeaef4fb671ed306b132e92d5cf34f2096bbbbf2ecac663b6076c9d2efd7bb83a6e08acf596f5ecc8227194abbd46b641abd0b3cf6ba0472807aa0a2c4a9) 9436003 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row994 : ℕ := (Fold.box 18 0xd9e8af10ecbe57289dca3533d75c6c1f5288d1333595ad12a7680cd82eb67b3d4afb8336c6c5f0cc3c86734b6bdd4bf3d41ba7f31ad4dba870ce2cf5172fe0c333f1aa0d2d0b6724c85672fbbdb923604dc87ef60dff404375a1d843b447bc882336dad126ee2c9d668b0621)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band994 : Band 994 row994 := by
  apply Pure.certified (n:=5560785) (m:=5648355)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 5576785 (Fold.box 16 0xaf6d7e4ca863a1608c539a5ea165a15cbd6c9a619a5cc485b671a860af68a162a15f9a5c8c577e4baf65936385599a65a1609359703c9a5b935685538551935370497e4aaf689a5e8551a15faf63af6ea8688c58a85e8c5daf687746af629a66) 1898626 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5592785 (Fold.box 17 0xa829c0cfe5aa9264f8fa1c612e4cb1343aaba9c995e76875e76abb257946a09d26569a2a4615a22951f3396a9c7d4630892d4eab9f47d16224f2d4888a4c60ea5a6b2d347e19cb4ea3eab1f52ab9a52526d88b6c50abac461268491344796af3d4d69295424d) 3750604 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5608785 (Fold.box 18 0x7def1a3be6c785aada71ad5b1c87532dd4b173791b1e0752fa05f078bb605be7facdf09d76ef995e76e2ddbfb1752f1a3de6733daae076f29a3cd6e259dbaf673459cc56ab19c6aa68e8dc6b7752fdbfcf752e205a884ede0cb986abdd4a675319b8d571b8d80c278b11b8e9) 5640141 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5624785 (Fold.box 18 0xa431e43c08a0b228119d2825fac92c4a7bad9ef2e58d999b5a8a24a0bae750f9d3ce89ac963de1a1a90f625fb29d30228078306a51d3a961a4abb92a9666d190f1a35d997e8a5fbd8baee66b79b71258d897f6aa5a6b3e1282f8aeab266b19b75a7ba39480a04eea0b22440e) 7488688 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5640785 (Fold.box 18 0xc6deab9adb3aaee366baa1aea61b573aff77c1a0f0d37bfdcf3e84c524f14a1c36233025baa92ce78b02db0d20c3572dc5caca6ac7c5d1466dc6cbe02af87db55bace7bbfc6f0d27b391aea82c889b1b12bc61b3e43e2b633757ca6baf16eb3bd30d4fbc62e96a6c1a42b9fc) 9355082 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row995 : ℕ := (Fold.box 18 0xbe68775b2cdedec308d9fdf00e7e0c0b674ed326fced1c02eb678bc397389ecc8d934548d14cb6e97c3a37832dc396307bac8c7b3e78d160b5a08c8c333ec4e0b934c51d82970113e0c72d73bdf1934bcadefc2fa07c552b2a43c70cfa53dcdebb6e61cfb4f00acc55378326)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band995 : Band 995 row995 := by
  apply Pure.certified (n:=5648355) (m:=5737305)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 5664355 (Fold.box 16 0x7c58a5cc91166e87b39697f1910a756ba5d2c1638a2c911b9ee2910eb3977578910f9ee27c59c16b9116833997f98341a5d2a5c68a20980083478a2aa5cba5cbacb37577b3938a1d7c5097f26e80ba8997fe9113a5c99ee79edc833d910c97fa) 1837370 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5680355 (Fold.box 17 0x7c24d9a9651451abfa221c4fbe7a8b288597d0e4019fe7b28a2831fcf5226ced0d038684d2c7243514b2e868ac4f8227f72f71ac784f56e511951ff89f94a27a5f19367ba21abaa42cd4d061a9441486d627a3521d868ac4fca7a9f1ae5a21bbfcddfe6f442d) 3667793 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5696355 (Fold.box 18 0x5eb21fdc1735e596657f6c9b8c8735f1d43e7a4862723674e1c69a6230ddb4a73651c67d6ac25e23567555b91e690d1c67769101c68c71b5de2326c7c1e24471a39cd8369145ab40788d56d0f76dc9b8b0750e19d5571995cdbb690d9f6946acd5bfc1752158f736aba9db48) 5526483 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5712355 (Fold.box 18 0x8981e7feb990a1fd22a1ae641c1a19d23afb9ff72c4b18eb326b018471e86939083248ac98fea78e2906e678eb89932340e922a24f8c95aba64518ebda4fd99e29e7f9f959ce3b1ea1a3df604a1ada2d189c71241bf9221e4fdb93deeb66493e7e71d49acd63ab390686943d) 7387042 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 5728355 (Fold.box 18 0xabaa33859b7c72713dc73f2bcbeca99707e3bcfff5af4af24715bfb0d872a80bceaefa51bb25b15fdb969f3f05abb9ed132b4546f381b7d12fa9db4506f3c9cdfa6f3b9c2032bceacc54a856ac8f1ef32eca8a2b5e1b0df6d1a9b0e5b3830bb2cf1c98beaa6c351bb1a3315f) 9265115 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Ext
def row1008 : ℕ := (Fold.box 18 0xe01435f05cf58f26b4cdefb593ed20c331fbe2dfb2c14cb0d385d7dd3836a19d7a572c53d0ae71b8ce01076460d926effa7cde3304f5d7ba780afd90e6d2ead4ef75f1acb01b4df6c6d777affd64a34851d7a2b5927d91237abecf3f74e0ad64276476d377f5eb0cc767431b)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1008 : Band 1008 row1008 := by
  apply Pure.certified (n:=6920507) (m:=7029493)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 6936507 (Fold.box 16 0x8759929f81b970cb984481bc6b23658787605fe070c981b2766e8cfd70cd7c117c0d81b770c4875c81b065865fdf549b8d0192a2767076747c18a38a766d70ca70cfa38e7c10767181b66581875d81b75fde81b89845766c7c0e70ce766f92a1) 1524602 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6952507 (Fold.box 17 0x8a034668defceec968fa6c0c95cddcec968a05b8509efb2fd75791cc39b1d932e6f8818c3b289fae308c78190b5839cddcdba58cd5c66ca117ae700845fcede9cdeaec956299c39c9fafef23b7bef3f5b9d95303257377bf61a119b0e507ebdc0c6db7750e67) 3088960 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6968507 (Fold.box 17 0xbf5a6ae672a2f5cdab9bfeae36e68f7354c4f6d5c8ab9d389cbb410e3e2eb9c16dbbb6e2db70af1ed7371d2f85899ec4eb67f9bf5a681c6b9e551a7ca8c6c59298098f67a5f9654aafd3b7357a8d6de3cea37189e0b40b5b756d081950cb9b0dfa7ec4f3844b) 4610954 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 6984507 (Fold.box 18 0x8148216047fdfdd27b78e05ff927a3a1e3557e7bde324706de0a9c7fd620ac478d2dd82b78d95d2967e72a0aaa89b11d8067b9f9b6637e7c221417d0b9c1af82ad6056b69689ff697332215ff7fdc9ee8f7ba0a05027fd6215ea7339df9d774aa61b7c7a3f9f9d978d320ab9) 6115078 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7000507 (Fold.box 18 0xa434a8b589d36a5e339d33a6428936026f08a2cf647bf935be9bdf9bc7685b49e8b64d8998fca47f0a6f766f41a5a1a47c49bc022bbea432ab8269d2de20b29e9ee7abd8c576699391ee696889a68669809a5c674c5a15ce85b49627e69a196316801094cba74c294c3a90d8) 7634361 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7016507 (Fold.box 18 0xc442afadeb917ebd01b4e62e469b6392d365c8716b73baf3d31c1fb7a8705f3c0006ac56b641ea6bbc43e7003cc181ec270ba696a663c177f32c9bd3ca6ec2bbe5aefd3a839eef60adcd3383cbd40ed909ba6caef70c2d0afac5b36dafa99b90b705e1bd36ee9d6b2082f530) 9123093 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1009 : ℕ := (Fold.box 18 0xc7f0f0fadd712751ced1a476216d456b4678c3ed777f9db3034085d87c72033c54ff1ff2d5a7f5180cab8f93aad72b74118e378b5c87d871b620ebcdd77dbad182335e3dca8f61dac7eb75c4cdb42f303fde05356f2d5c6335eeced33b4e1c528793a0c7e674081c26ab4c31)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1009 : Band 1009 row1009 := by
  apply Pure.certified (n:=7029489) (m:=7140191)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 7045489 (Fold.box 16 0x749e905c6f0e95f174a07fba7fb47fb68ad36f0d6f0e63f27a2b8acaa1067a297a266f0d749b9b76905b95ea7fb17a2c697d95f2697e85496f097a2a8ad0749b749c7fb269816f0d7fb87fbc90617a225e6685457fb68ad0749b7a2269829b78) 1545142 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7061489 (Fold.box 17 0x773f428f5dcfb2b8a7a05c28e5fe46f40d8aac45511bbbce35e7743bfc8a2acb04ab71b3ba3c1e8130fcf87e045565dcfb0fc079ffc5585c6c504b76eebb8dc1fe50e368747bb7789fe2ae3648257ba3f9e832e8e97738cf051b0a90fc5747934b29b09ef41c) 3051362 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7077489 (Fold.box 17 0xabc15e32ec5258f08c1e0e3b82e66d7e3db42360f4aaef74c5eb14cdb6cf2909682abf14dcc6ae6619471d27f5f97afc616db9b40a6521682aba50192d7d8a431dc56289a37655de3128b51efbf2460f02fc935775bc4f6944a98d19f7dae8250566c50583d0) 4548426 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7093489 (Fold.box 18 0x70129fd2879bb5fd4f7b22e0dba7860e029780ab5f2247594dd63f7ddedf2197b305d6797014a08047c8160dc483719ecab80a3df79779badfd4a67c5a0dc772c91e1678630df1eb6bed1e15c8207dd0c984cc1f20e84cbde6dc7859a2eec6bec2134a67cddb52772d361334) 6046379 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7109489 (Fold.box 18 0x9117255319abfa70d29ee7e70c896a324fa0980e676309ab863ec9a041a7627929364f8a9537e81149544aa25c9d93e65b9a308676239abfa605884aa2975d952e66af6a732e81008fb22706ba46d254d5a30ea761b9d8fe7b72911d2ce818e512ad578e52a4433861567644) 7580401 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7125489 (Fold.box 18 0xb207ab801b791f158abd1a2de9bb7942d8e1af62304f0c5462bd0cc2922ce01b0c4ebd56b4c8ae965ac993102abd25ee3fec6b72f9e8b8f2ece289aa030aaeb0a22c2d0be87ef9c4af446f432be802c825c55dee3e8bd206d8cab4ccb474fa86571029ac832d86ba8652f48b) 9051939 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1010 : ℕ := (Fold.box 18 0xdbf073f44e14c36f82cfb3b64def051f3980d52a7545acfbb328d3ce60f3414ce5cf2e62cfb4f33f1dd6471382d67df1898cbaa35f6dd27536f40e009b7551dd3bb2890d3b0f6a2fcd04f2e9ed3a0723b3d10375451c8e2b64e8dd51b2e3fd939359e6dea2b64caca58733e9)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1010 : Band 1010 row1010 := by
  apply Pure.certified (n:=7140187) (m:=7252633)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 7156187 (Fold.box 16 0x88ad7dc7784683356d5372c999118338939767d772d152045cf06d53833362647db97dbc9e8f832c8335626878467dc15ceb52039909939988b36d59577b72cc8e1f83345cec72cc784272cc626a8e218335520272cf72d093999e8888ac783f) 1486254 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7172187 (Fold.box 17 0x8dfc44419b4e6e56580493ecb20c42f5c590b537f61e092da5d7560bab1a0c40cf766a80b69ce3806f5b778283699a21fef5bb72a2b124e37d90b9c7ae72fca5891506148055c02a9891ef5b872ab39559a9ed0b94936c33dd20c34eacc83134443deb8cfb21) 2987314 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7188187 (Fold.box 17 0xbef8e2306c509628cabd4df72b5db16809c1aed89dae5c74737b1405e12ed0295213a65fd9fbb482572e5ae92532beba5d7dc9c18cd32a327458351b152c58fac4bb785ca926db60e62d341eaa65d548ba83a793a4c9d7d484b117167f7c717d8abedaff72d9) 4441819 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7204187 (Fold.box 18 0x800ee00377ea49e4e077db6058c905d5f53d79469d9ed7d4d5b93b7bee5efc2793edcef379325d9f489989c9ca7a9459e2077e0df53e7fff9cefc7eb66003c77e21a36d76745efd171155d4af68dc1b96473c21c9a872655e51682c89ae64800a9efb97d575df927d4f5c9bc) 5937588 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7220187 (Fold.box 18 0x9715a7cd29c71266ea944d26c7cae2a251568d97e4bb592f9a2b02945065c228d9124b8e9b0e25692a4b063b9498612306a92f9a71dda08225bdea1efe97ec9708a0fc7944126c7399b8246728abb640df9035e4648903165c4899cf235d49dd7661829dd8a5c31970b64bc9) 7395384 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7236187 (Fold.box 18 0xbcecae38dbf95ae8a9b3622d89cce9b2c2d9ba31acd7cb61c2b228b61bab80aa9f2ac7e4b361eb7e7c112e9213be38aa1f2ab4daddfbb8d6ee302c25e2fea6ba2be918ab1fced32bb0b2ab28eb091eb26caf4c2d83da885ede0abe4d2acc5b62a6e344b8e0ad888af5f6a245) 8865173 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7252187 (Fold.box 18 0xda97b3f44e14c364bccfb3b64def051f3980d52a7545ace62728d3ce60f2eb1cbab7239ccfb4f292bdc0bb08bcd3cc71335c8f8b5f6dd275369dddeb0f6feedbe2f232dd25836a2fcd04f2e9ed247b23b3d10374eeec8e2b64e8dd51b2e3fd7e075483dbf135a04ca58733e9) 10357933 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1011 : ℕ := (Fold.box 18 0xc9e177cb2c737336ecd47ff5283e1d8f6766d73d747a0db32f31f3dc9c351dce34d377a6c06cf5759dc87b671fc9c6f5745d86db66b8cc8135cbfcb1337207d72339788cde576733cde4b0748c479ae6e7d5e4f5c83cc822f1d5d72a36c5fd328b11e9d33237cb7cdce3923b)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1011 : Band 1011 row1011 := by
  apply Pure.certified (n:=7252627) (m:=7366845)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 7268627 (Fold.box 16 0x914f7bca812771058bee8be98129766471078bed8690812b8bf06ba69c138beb5b83915376646ba6812960de5620561876678689561d766576627bc496b17660766a56217105710571057bcb60df7106766a76677667812d76646ba8710d7667) 1471459 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7284627 (Fold.box 17 0x78fb3872e0ed0d711764b48915ee9f02007e55473a5e3f2e72d8916b873244bb17886b83bb289f954cc4f6e3c37181b8beb6c47ba4c1db9581907646b844082df976e724810339c7dd910bc367ba538741ce48e1ca83b4371a9e3d6d7177645bc7a5a369076b) 2931459 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7300627 (Fold.box 17 0xc6afdf49acfbf3cdfa935e609ee5118293c3fe60aef05496d22c965d49473b3592c69bbf5b4f6efd567b3a3d3d73fab9f13200b3ea5ca5e64037d46a67460a8eeff967bcb3e95491e79cd2762b94855eceba0f4242b3eecf38ecf9f5255b3e55f4e279c58d5e) 4400614 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7316627 (Fold.box 18 0x77655fd777a0c9a27278b1a08717cb79ed847cbbdf3007e101dd688773dd2a58a26a030b689b9cd7c7a0cdc7f26f51ded556f4c5acf9735a1d82b70985e83277522185577659e80c7b5edbd366b4b5879d7a0c5d80174aa5a7df775f5cd4574af5a7de7cb35ed7f734f21db6) 5854211 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7332627 (Fold.box 18 0x936726d7e920f217d5975de887c9a0fe6836a212e5db19768a2d6ea0cb24809a628e786a85f3648309b63e32a688a9e5d5d934ee2d068e072683a8c9a262e79755a930094bd652bf9a0ba3d3e8df79f7aa9e10652b794aca02959362247fb94b2a3d3c9a0b672e48f52a8dbc) 7316954 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7348627 (Fold.box 18 0xa35f6f7e5a75929ce9af53eddabbcaaad800bb5b2c829b8adea28dbcbdec27ac21baf2dd9de72cd43bca9ee255a09e6e26db5e9ec215ab4fac808a5e3ae7fab74671d65af5a2d7d4b355ea25da9ebe621eb75babd31b1f3a7264b3526c7beb0a529268b3542dd5dab467082b) 8734259 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7364627 (Fold.box 18 0xc33ff7216c49031c66cdde747e7ddde7577cd1ef737b6d88bf2757db48b3756df52b6d0abc7274cbdd739b5c83c5cc751f7d31fb46e4c73335223c86c35ccfd328b8ceccc91f51fbc9ea301fac07f2d6fdd1ea73cafc887ad74fd088b51d9cc8730c9bd08b3677fc9d3b7d03) 10187930 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1012 : ℕ := (Fold.box 18 0xdbbc36997dbbab2013d680af610c68df44d0c40e72557cfeb3546bdfa9b59f6c56c744b9e248f69f1c7eb769d3e246b2fb2d917f49b7d3b57547ac952715aae3aeb3513cfea734efcfeb769c9d916393ddd27578942d68575a6cd140f256dd52b369c0d7d236ee6cfd0f3a7a)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1012 : Band 1012 row1012 := by
  apply Pure.certified (n:=7366839) (m:=7482855)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 7382839 (Fold.box 16 0x69fb749399b08479748e847a3f946f4389c56f4584766f42847d749379dd5f5b6a007f3179de7f2d749279d879e069f969fb7f2c74977f2b8f1079e169fc5a137f2984786f447f2869f97f2a748f9ef6847a847769f78f0f847869fb4a2869f7) 1463622 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7398839 (Fold.box 17 0x7f05bb896116ed90f7470bce195d40de4a6f2e38e71e700de48771cc37a1d1c4ce667716c229d7d3cde5f6c8538e55d1dac3d86c81324cde6f8ee358ee634f05c72ae8d679bbbe31df179187464903f849c72d1ddb7f0b3f84de6eaf8ce6f2eb640d920ef36e) 2875349 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7414839 (Fold.box 17 0xb66adf26aef05380aa931d1fba305147cfa937d73dec4955257b6695c8aab9eb47c4b3c4e1d1a10f5775bbba85497aa4e13d2f9bfc50a2e9a555cfec64c4f532e4033d3eb11e5dd86e4238c7fa681dc88703c9a707b3ce5893ea4d76791b66859de299db677e) 4304276 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7430839 (Fold.box 18 0x75879e5e375925b1207c13db13a61ad1c6256d9c5cb7e72e51cb6978291c66b70405d0a07d6adf09265a7a003a7c1a1c0e974311bb88645e1cb6c703e1c64482bb9cb6f7ac3dcb6678259d6237d6aa05937034e004b7c1ca0b0f74391cb9574325e0aa7c1b9db516d8e5db55) 5753050 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7446839 (Fold.box 18 0x965de4ef59127639b398f9a054681326497687e062a1093b9644369a4ea49bc8fc5244389e3e673e783dd2640d950ee24ba97a6e1a16853324ebf8a82239d49f9ee3f069657a347997a9e7e41965ce8e268a79e69589a5065f1993bca24de96586598198ffa6e6a8d1524465) 7202760 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7462839 (Fold.box 18 0xb870ec248ab5d6a7c7b71e668e39e066cc819cd6e92eaadee6bcc6b484ad205a4bd6b78eb872ee738a3502e1d9b8716980eb71a2a25fa208ed1c7a4b7e8db3c062ab255adeea9d50aa03ae1d6af4370173ac8def1a5b5d66d7adb090ea7eeb1deae1cab3366e1bda89aec233) 8610469 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7478839 (Fold.box 18 0xd3e6b4508d3e531ad9d3e3ed6b9c006b3a5ebaea70600c81572fdada70b3aa0c18172029dbc174a9ac16435f61dbbef0b23d29072f99c94372febc17cef652dd273202ec962f1598c578f4a73c81c77ef9ca9fb64b3cffe34ac0cea470616d140754dbd298f451dc55eb2ace) 10052573 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1013 : ℕ := (Fold.box 18 0xbe6db51b5cf2fb8ae6c398375c0cb6a356a5d9ab7806ad31ef0e70cf4a37076d70233d52cf4c72839e68d74235d846b475bd46db7107cb66efee7d1e536b5ccf42f7b2cc8cdf6147cf43f3d11dd92b2854d07cb6bbad701b70edd46ff6ba2d1ccb3cfed6f9f4cf4d85bf4c77)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1013 : Band 1013 row1013 := by
  apply Pure.certified (n:=7482849) (m:=7600693)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 7498849 (Fold.box 16 0x6d9077f7631c87a877ff6d897d3677fa77f8a1bb6d8b537472c468535de87d317d33826572c7826a7d3377f77d3772c56856631f6d8c72c477f67d3272c34e3f685072c68cd96d8e43d76d9177fe826d6d8a7d3768564e404e4787a177ff631f) 1395568 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7514849 (Fold.box 17 0x6d6fb8059a0d6ff5f65a4b5699df74c60a7a74bd429e9c2c5f572a336b6d9670efbb7a75b41f1d510efb975413950de9e2f4eb6d6eb94fddf5ed5ad7a7336ba1d4faea6b7538b56cdf456dadb5b323bed1a0f509c77a71baa1da0e2bb90729c43bedcaa0e00a) 2801473 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7530849 (Fold.box 17 0xa161d1fe6709b8ba091cb50ae2a4d53d85b8ca573ca7b393d74b0f850aeaaeef719db39a4b802e321579ca69ad1fcaa4dfa055a1614f632c3f35259b397d9caa85935782abc155e52e3454d2096ef5b18a8fe96211b0fa587f6af0542a0a928e0516f7e961ee) 4211057 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7546849 (Fold.box 18 0x69509c9916d2d9f87d65679ceac726a1b9e578e6dd95f6e7f9c96776495b4bf7114dde7b75041b4c9779b9c4746fcfdd3e76fd1a125d73add907a711d5b4d16fd2dd93571171c99173af1ba137e195b4c7710cdde6b77911f335764bde8c46d341ce9b7261dde957a32dcec7) 5657460 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7562849 (Fold.box 18 0x81e0e4adc8709e6a49832624ad28afca2bb0993be505592b522155955224feb954a640c38d95621699bd16311185cae362e8edae4b42916a61c219551a2bcc8afb25a858ed5645ba8af623b629d21e3b3d8ae8e55659022e55788ede25a8c8ed1a4feb8c40250639a86a310c) 7079588 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7578849 (Fold.box 18 0x96866b73da222ad6aca5fcecbd8a4cc2a26eb5a02e0d6ab38e8dbaac8cab723b441ead29a764e7e51b6ec2a7c7b05fab739ac872cc4ca8a5e6eb8b449eb201a613aeb0a9f9c6d63fab39a9d74bff929825a74c2c6f2ac862c1ddab40ead20a22c2acd3ac80ebccaaf2c68df5) 8448505 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 7594849 (Fold.box 18 0xb42432890bfc175c9cbfbcf4778c120b2d81d1f434cfec78caea6ebe92b37e4cf4af0f0ac64baefa5dc43f13ebccb3f1911ca23f334ec266adae5c8e4f4237c11df47bcbfcdf426ac4fab190fd492f0977c4ea75202ce01742a4c79473d57c8ccb18ffc78bf23cfcb8072350) 9865950 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Ext
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def row900 : ℕ := (Fold.box 19 0x71648d401da8083137c5e964db9f9982bb6e1171a2cf9ec1b6dbc05185e8f2f2355d57faf5ce62600cc871e47bbaa7f69fe7015c9d4e9b6da76640b08fee027036de78c31adb485d5223aada66238e340dc66136f27754fcfa0c1b6fbc23d75ac72f9eade4bfb12d362602cc295d550bab22)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band900 : Band 900 row900 := by
  apply Pure.certified (n:=1280165) (m:=1300325)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1296165 (Fold.box 18 0x9f1bab98bae6727cff9f126ba0f8fe42f5adc52d7331b9f423145088716ba12b619e7d7e9f27a9b84cca02f5f99f4e732c7a6bca7cf19f5cb6f56c5102d769f2c3a5e3cae632f65ba6a8314a2b60baf6d7bd81f51ab9f53b5160886c33338c539e7c4fae3167c16bd846f697) 8796533 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row901 : ℕ := (Fold.box 19 0x6fb78fd621a10db7e72773b0e7099bf722cba56fd4efd655a0e1412ce86226d7f81ebc4c14b26c17b0c489748a3bac78265ec92ed836a2e89d7af12fd4b183c1acbd87384ce7039bf1f2cc136fd98f5aa9afebb9c637adf9141b92a2ab07cb55c7cba5a5b057bf5fe8d8f6c915d9247b4282)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band901 : Band 901 row901 := by
  apply Pure.certified (n:=1300325) (m:=1320803)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1316325 (Fold.box 18 0xb2fbb086e954aeaf1bb332307fcabdd672c5b33b308a48dcab0817d100e906dc208f62e6abbbb267f953b361e2c98fe730d954725486ba9b325c8956fe72e3abc26cc9db322a37efb346a90c5a421ecce6aba8ff788700c2aee695542379fabb7b442fc9a4e54f5a41b6cbfb) 8615041 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row902 : ℕ := (Fold.box 19 0x791e50091a102cc02bf790f8f93cdb848b36ec80506cd5ee1ee43e5c950bfca195dc6fdb52f287c52b7529b86638d5f7cc36f9801b88f3e57084252d4b69e49f38d6466b7f0f4fdb80d41ffa80600c64456ef02dd566e0f2c619dc6f83191275622e37f5511143dc666af0e3849a9c7bab18)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band902 : Band 902 row902 := by
  apply Pure.certified (n:=1320801) (m:=1341603)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1336801 (Fold.box 18 0xcdc26a417b7df2df11b7c62c149bef5edf63bef9e2edbd5213198b92e962ed2b7be2a3efdc80e111db0766a3fcb7e82fcaab085adeefcdf5e6980cdd4aa41fa1b731992b04773694bf1ae87318bb11f414a1c4e6956a1dbe8725b7b6edef4757df54959306ac1eda9296874b) 8580709 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row903 : ℕ := (Fold.box 19 0x77354ee575776939d1e5dc30ca529bfeebf3c86fe2cdff1e16352981568cf8e0165bfe0327ec89446e6fbd94e1b80315ded6d16fdeacd2b5a17381ad1699ce463d65e7e758d154df8fc346645a43efcdbd779037e82739ecee4098629b7f069427ebba69867bbf3a77ace4fcd31ce1b3b91c)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band903 : Band 903 row903 := by
  apply Pure.certified (n:=1341601) (m:=1362729)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1357601 (Fold.box 18 0xbc326f05490a26f0c77ae2e7cecb4e0f47679f28a99eebc1e1b24fa68769a78adac22592d1f1a7cba98332d3ed97f86996eb4d1dec86a663a9939a6886f0a7bc4c242c9bbe369a1b824a6f0ee90b765f59c3532b66c980125fbde7abdec10a68370deebc25b0d75b4c7eb68f) 8284602 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row904 : ℕ := (Fold.box 19 0x6701ace1017fdebe41a63898b8cf1d51fb1d49801d2c000dd4e0355346aae2ea6d9d62e3e31d71bd2f1d860e26454677c6aadc495b937b8e94755b7000859ccf3001658e52dc8ddb8bebc6ef71b14eaa520ea0472e45c708dc685d5943393571b08b1b15c778b55867c558e33e1d54935553)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band904 : Band 904 row904 := by
  apply Pure.certified (n:=1362729) (m:=1384189)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1378729 (Fold.box 18 0x956d6011b9c8fac92f9cad61d3baaefa7383d5d2e39f69caaa730b9cc6672d6ced0f00e3b1faf1da6b94471d50c7632564eb942f0147b21f2e560b218a1dd98758eac52a3cbac86f959de8fb4dce7774678760aabb6b953e8f74aadc200ccb952e73529cc4a39a9a3f7aabac) 8309576 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row905 : ℕ := (Fold.box 19 0x7dd9ef4e5a3da5b642f85082e7215c04cb47f66c754d91f9b1f132c516922d09cca06293106876fe2cb15e2208bd5077384ed1f1df7e9bf0927dfeae6d41342ba68475b0e0af0c5dc45b63ad77112dfea5b19ebb8517a8fcd92b9c056bb72e657c6dfeb1dc54b7fca659bed947e21ccb486a)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band905 : Band 905 row905 := by
  apply Pure.certified (n:=1384189) (m:=1405987)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1400189 (Fold.box 18 0x934eed8fcc46368563bd772860fb6636a0f49a48aa1a29a55e8529af6d6f501bd7aa31aaa85d64d96e050f49caaf5ee6915c441b11e9c4512690d774c5dd1c8c5ce1520c4576a0c4b67bea0e58c3ead9a4bd726d989b6632690b8c4fa8510c468e6961a8672f5b0b665abd3a) 8367827 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row906 : ℕ := (Fold.box 19 0x60748c7c398f85b56d67f788979b5c6e5be0f082e8cceda5ab842e7d378a1ac10758f4e3fd1767426ea33a0b8f3a81175284dc979c7643a9a978966c129dc772b576559964d57359d79ba97c63dbeea57daaa9b04af7f8b4d5aea0bd2b563d83142c7ad9effb38ce17c0cce3611d4e0b726d)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band906 : Band 906 row906 := by
  apply Pure.certified (n:=1405985) (m:=1428127)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1421985 (Fold.box 18 0x8338e0cd57c56a44b0ba691b9eca5c5ecef3ba70660249812e27cdba756443d831db73f78a00e7b5aacb3243bd9ef2acddcb3b7eb2fbb37aa44c9ace129770832a228759eccab2cd8330ece1c89fb67bc6b3ace96c9acd4628cbc87620c909ee3a5f54b38fe5ff29f0766042) 7787525 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row907 : ℕ := (Fold.box 19 0x7d9c8e673d609cbd10c7d754b076dcd2e37f9870064fb3ca2c693d16069354cb971a4bf32e2c69346fb235609d2f85d65d68d26d1e8a3b9b3780f76b095de905364eb69428cb865a498b12a26fffce6c7e0344c21ec80e74faee5b222b6421844e8f471db222458cb6fea8ed4a5f5b83130d)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band907 : Band 907 row907 := by
  apply Pure.certified (n:=1428127) (m:=1450617)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1444127 (Fold.box 18 0xbe8163ae96cd62a81ca335e04d8a3216a7d0aa0f2f9facbfbac3688ef2e5686a325e2043a3246a87673956206395b7e56d4b0d42a86bbe7223b51be856c3099c8867126a314a1fbc9c81e8d48b0a9ec305b79468ccf959d65654be66af9ba8ed8f2ff38ed6a3b21a9e923b41) 7945924 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row908 : ℕ := (Fold.box 19 0x4982cf097dab5b3a712643a6e9ca1e14bbc17789058fdd715ae5bf7578c4f0ad9a5c673a9b2b82528e32d5c6a53a7f688fdecf149ab6b3576a6acb8c862630ccbc17b74e7ec855d9e2c3c1f860faee9ae59e01bf79d74e88f7065c64fc2ccb7842aa07619098b06ef6448ad5c55b8a4bc239)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band908 : Band 908 row908 := by
  apply Pure.certified (n:=1450617) (m:=1473461)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1466617 (Fold.box 18 0x64806d33f933ee82c17f65682e9bb79a4d5ddcee6b8886b056b86ecf8bdfc6eae12576c0cf7b682f5bb756b8cfc23c64d2da0976684c85dc23250b4c5e4d45bb52217c58cac29d879a1f682878c96ed36da75dab7f49a0eed355a7712321b7f30217cca0b2267f6933c2ed91) 7822916 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row909 : ℕ := (Fold.box 19 0x79a70e5f91f3f4397b0557eaf9f99e67741ce46fe5ed2729a496b7e5c6fd20ecba5b228b989965ec4cbe5197e237ee055906e629200c332f5e8a0a2e64f9a4fac01b662ba0cbe15bf1baac6a799fadf861e6b737d7b730cb008a9e6a34020d65fe4e6169b234b7db179b96e5e41e69340133)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band909 : Band 909 row909 := by
  apply Pure.certified (n:=1473461) (m:=1496665)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1489461 (Fold.box 18 0x9e3f243dab20ba0f1476a5ec84297a82fce99e5925e468a5ca5e81b1e3e78f99e36a930d8a75e78738a836934776c7e78c4ab5e62999bf09e795b979f6adc597aa6441b9e25df554ab41a29e3a4e41c0ba97982ade9ab5aac82397a7eacf697b060f46b8926295497bce92c6) 7634823 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row910 : ℕ := (Fold.box 19 0x6ad0ec23c5d1f5bbee8747fcc1f45df33bbe8d5aa9aefc85508fb8ae3714e4d5c71f93d3a4976dfe8fc945deff38a9f8b380f5e35ab8d3beb167b12e90fd9e30bf131610baf61fdb8163f2186afdee28799e64b569f645bebba5db8433bd4d74930ef931ec1537042779ecc24055dccbbf03)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band910 : Band 910 row910 := by
  apply Pure.certified (n:=1496665) (m:=1520235)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1512665 (Fold.box 18 0x953763ace953d6f0dd8edc99f24af35ebcfb6e7f2f0e76e4baa3148ee123b8ec2a0ebcbc88512bd16a23be6f59af5ea550fa2486bcfea8b2e55508ebb26eb681b3ed6e688572bd0da26b23b28885c255288ebe9ed1c9549654989bcd26f58a25926ea58835e3ada88406d733) 7550009 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row911 : ℕ := (Fold.box 19 0x5c63ef2291fdc73176d7922cc5b65e4b5be23265ef8df2457e94349b76f854d8cdd4bbcb94a452da2d278de4a93c95e72a9eebd0197bb3fbfd59456df105be49b95127c462f23cdcb29baf5165f54def31f126b49015f9aac5a158b06b62cb6610abf605e47eb7c5a69332b8b55a49cc47fe)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band911 : Band 911 row911 := by
  apply Pure.certified (n:=1520233) (m:=1544175)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1536233 (Fold.box 18 0x730ae196c9977e7f49ac8c63281b2f6a7ef97fcf6b1da8637a329f92f86656b7977a18156c9a2987da636eb23a8c8aa657d7fcb6b2567fd0a326e930bde5fcac7627f1eb2e46984d7fd6231fba6269ff4c7fcc63228796aa653f8caca4c209fc62654e92fcd98ee8c88298ec) 7198346 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row912 : ℕ := (Fold.box 19 0x6ab10fb01992173d3836469707c419dcd3d26b5e276dba4602aabb97a6ddb4e827e27be33b157100ecf391e9c9309d85af74e8349920033bf857e9ad55f5e932c382467846a974db740c373e70f62cf3319e30bb9fa7749ac2be9b6eb355298d2a4e82e5c3f7354cd6dbcefaec9c42caf1d1)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band912 : Band 912 row912 := by
  apply Pure.certified (n:=1544173) (m:=1568491)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 1560173 (Fold.box 18 0x96eea8e59971ba8ed684206f35a8a3aa5be78419a74d9b673242c190c8a4326970a592ba90d7a7520b67b9de0e7dc465c5d9708a293f7dda210cba374725538a5c5c52a90bd2a7c6a385e8dfd90aaa5c669d6fe430077906106ebcb1a5c139d4d21042840d68e49a9da229f9) 7338415 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def row1018 : ℕ := (Fold.box 18 0xda0b371a4d413f5519c5b678e72d8e573883e138746b6d79df84bbddb4359f0ccf5b20a5ca74f500bdc69384f1cf51b54fdd8dff5a33ca7738002ca71711b7d1adb5001d3fa35014dda9f4688c9393168cdda177b81d2cfb59d7ce0dba1d9e00f76817cdf53637cccd5b8499)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1018 : Band 1018 row1018 := by
  apply Pure.certified (n:=8090875) (m:=8218309)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 8106875 (Fold.box 16 0x6a276551655573cd56dc56dd6ef76558655282476a225baa8bea78a36555789b60806ef76a2773cc6efc78a16a2473cb5baf73cd73d356d65bad4d305bb3520b7d73607d65556554607c7d7078a1655365547d70608260826a255bac56dc607d) 1287077 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8122875 (Fold.box 17 0x7144b29bd94f2d41e62cd2eff9b1d0d42173ae350919e82d4117aedbb0e5d860f5cc62d0316a9bb76ff6f71493b0e18b4904485e01b50719eb49f126c702a2b9780ecf3d848ab76b97808c0d673aabb0d581b4e2865b99bb0d5cebce2875b99b50458b48d8dd) 2628402 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8138875 (Fold.box 17 0xa15250a4ea21951139c7951d8aabb95ab39ef0cbde27b99476aa16156b12989b55ea9a13c973e8559645f9a2251e2ea2116e0792e04bdba554aff31a61dca9da41e53429afcd4e3fa4b8925c0a3bb5cb265ec947739ee4dde66d24542a18473d30e641ed342e) 3944911 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8154875 (Fold.box 17 0xdd466c38f6b91ac3dc2da7239791f5baa2dae769da361d7c41fe6ecf11439205a2a9cc706509b320bdc48dae46d7778847bf90bba76ea231ec1771dd87ce9cb714f798e4e22ae9d3ad1db68e6e47b75e1f31d3ac2fcc75fd13f9bb7b5bfb6d37107f1e9da280) 5262514 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8170875 (Fold.box 18 0x8c8fa23cb88f9628b47f58a2d6e928f21f2d8a2ce0bf3855ca2d7090302240c8a30615928423a07078a28a2dac86951fdad8b5e2241d808ae370378305e07188f8202227cf4a07008a371fd7975c29cd7088fb6374981c1a1a4b809025da08c98a1f14782323bce7e28223c4) 6583705 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8186875 (Fold.box 18 0xa340a91b09d46a8842a0caac64eae07679f4aa6ca704b9c0ee9687b06fe839ba21467059960d26b5aa46fa91ffa20e66201aa6d6a9e399a06a0209277a4e589c14a87e89c02e6b57a47ea669a96032401ea473e96d999a5ea0139ad76d04cacd8a96879138aa0259ad2691ab) 7910791 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8202875 (Fold.box 18 0xc23ff1273bc46eec66b3dd738c5beb86cb09c96b6d93cbd7070dbfc979ed4abb9ebed941af16eddd0bfdb6ffaebb16aec49bfe3312cdb3dbf090aacb1ebc0bb780ee284b50b2fa68c24ceddd5af0bac0dec372efafeb510ef123b2aff215cc712aec58aca42ff86af162ff5a) 9204850 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1019 : ℕ := (Fold.box 18 0xd30f6f771e867f63f1d338f5194dc9af5f8dcf98b5fa3e728768fbd1e034811db73b76d9db62742e7cad474309db56b4c86e146b932dda25f0f28d32bf4c28dc8a713afe27eb4cd1db74f6447d7fe36450c9a6f55cecf9b2f2ffe001b47b6cad07720dc877f9d1ae0132ee2f)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1019 : Band 1019 row1019 := by
  apply Pure.certified (n:=8218283) (m:=8347729)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 8234283 (Fold.box 16 0x5a40557b76c068816d466d3d76be76c276c26d45688163c1688463c17208687f5f005f036883557d6885850363c06d4568806885804268836d4250bf7b816d438e817b819348720355835eff63c363c16d4263bf63c455865efe720476bf5efe) 1312144 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8250283 (Fold.box 17 0x5ee8ad135ed86d0cf7b62ba209b4a2e3cf686bb8f35d10cd58b5eeeb4341c7a8d0cf63a72be8168bcc28f6d26b7c5dbe06c7616d24ad185d12caf9f6d262ab5dd128d5987dc7426fa1d26df135ee9af7519822c293660a30a459820c29563a6c39f5b49eb914) 2607265 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8266283 (Fold.box 17 0x897fc25faa15d342faf705c6eea14338fb9c77d557ad093554c8e40568328e6b38e8a38a484ce1c8d341da39252fa2aa993dad9a1a44c12aad72aa5a134c5eb2aad34be5ad18d7baea1a53db78720cf6627b4d17be97b8c5f0a261f42598bde600367b670e42) 3881649 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8282283 (Fold.box 17 0xc942d8cfbb351975bdeadf8c47b337b87bd2c7753837aa1cb5bbfd8ee20f83ff975ee5a5e4a22f5cba0bfcbb66bc5f6787af0cd06b5d8d72f157636d7835d87f8d89c1f6deb0ebcd7aa21b3c7bb1564a6738398918c94f5ebd6ec79b3b1bb19feb675e118454) 5186225 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8298283 (Fold.box 18 0x82161c63d93e12087c8ba0a33358df8629a08222e25018a6f637c773f6229a48f23e1b5e8b915fa3d7b009ff0c80f51ff3b893a620377fc7de75583599e75885addf0ad8df9e33178945a12368f31e331079d3211e083501e2a97b0ca08627521e03d2777a259228a661cfc0) 6488352 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8314283 (Fold.box 18 0x974122dc3b5fca74b1a1f9687e2a57e28c6b9ad4e95eba44f29a93915e28c72ac8a695aca444661c1973aa6b409e5c24a82a575ab6bf9ad52456c9e66e5cf49f8f2328bab61a87c9a7d9a8324ac9969f46960e674af99aa240c29bfba794c9289e7970902d6c558a1eb23743) 7791516 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8330283 (Fold.box 18 0xb36d28246cc496eec5b5ef2e5ccbbcc30fe5b2502fd39c2d62f87fb36a6e0f7c2d870fc7bf43ec90daeb5adbf1ba88ad2adc654f1e07b5d52acbfb70d2c440bf40e9524c534eea64c2d9ae5bfc2e770b47afe0ed297aff829096bcdaee09aa7ac6fce8ac59f27f0bcec68267) 9072944 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8346283 (Fold.box 18 0xd0b7ef2c2e4e4b63f1cfb5f4837d917f5181cc15b5646e4d135af0d0b473eb3db73b641ed7df7302bc751734fcd7d3b4329deef38521d6a2f0a7ad20034779d7dbb13afdefbb4822d91d7563ad5a6f5fa2c87b35120cc17ee4f3e001b3e58c621f68b1c74c393bddee76e4d2) 10366326 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1020 : ℕ := (Fold.box 18 0xd80af84ddc445f3abed59d3487adcaf7319ae5f6743f7d7f2f2ce7ca1171a7dd92eb6dcbcb4435b4de143b56a3e397f51d3c1f7368f9db7171efbd36277243db86b1a4fda5136e4de39cb89c2dee8f4d76db7cf6d6fd34e33ae1c43b3441cc67e33166c7c4b2820c7c3b521f)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1020 : Band 1020 row1020 := by
  apply Pure.certified (n:=8347697) (m:=8479213)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 8363697 (Fold.box 16 0x703e6b8f5d8574ed66e35d8b66e674ea799b5d897042462b58da6b8f6b8f6b94623a62386b95704066e758e0704158d958dc623866e26b90799c6b916b9087a458e074ea6b8f7e4266e246255d83704066e6799c4f855d896b8f542d542c58e0) 1258342 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8379697 (Fold.box 17 0x6b7a33655a46ed24758c82eb8e0b3ccd9c8528b10f59b38bf886b7133655c084bf9a6220b6e61ade8bf976dce2fe4dade0bae45fca3365d91d6bf9772792eba1b738f7a9701fba66da484ee4577212560d6c64c4465fcab114159c0b63b6b772d8d19b14d23d) 2535795 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8395697 (Fold.box 17 0xa3644d03271712ace9559c983abc4b38c9b869cbda66835260ba5ad50842b2cf21729eb2d0856a97f2615a111c4dbe27013d579c5b49882558d2617a5b94aae68d87677caa5d4e33a7ad74b719ebb42806555b3d6989ba460be0ad51cbea809caab6716f500a) 3822782 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8411697 (Fold.box 17 0xd8de6c6632225911ec62ae569f88e78331e4976443f2b837e63d42b61f475a39a84ccd33e8ef376199a5cd8e2643fafced9a54d1d661f1f59f79efddd8660c4f88a1cdc5dd826d96350bbad19d8dddd3d318afa85abce36699ad7737e67cae960c1f3e0bb657) 5089405 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8427697 (Fold.box 18 0x85f721c5879271fbdd8017ddfe98bcbe05258f4d5e93d7a52e09a3839c9f7358849617b37dd0209d785f8e09c18849ddb427ca05f728839b5f72c839de00728f409d6a08bc3641ca8cec221197efadf75c871f1f6e87eee9f74275a69fbdc7223dedcb7b805f7097ca42132f) 6350073 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8443697 (Fold.box 18 0xa2eba82469178a4a9d986a2585fa545e4f47a79fe58679747653c38f3125d1fa1c4282439ac5a7dab9e4ae744fa78de61998e0025d13a2dee4f31a1bbe7441a542a45d29d236a7b0afaa29e2a9f692668b9f71e81e79be3261d0882ea6b0d894ce53b68f30a4a6c961ea6b32) 7610748 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8459697 (Fold.box 18 0xbd81eda20a897aabb8b7a06b039bb3cec77ebebdec2c2b7a56d09fa6502b4f9b8e2eec9bb1e3ec7a6bd80ee34cc473ae314a6466de8ab9fdea26cbc516f5b7bd89ab4cdb318f0d6ac350f1b02bc4eacc44b8e06e7a0b300ec2e8a7646c787a631ec74eaaef2b025a7762d58f) 8883232 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8475697 (Fold.box 18 0xd5bcf6935bfa9f284eceb332cd2d49e71156e03373187d47df1a77c44e7080dd36bb5b5bc6a8348dddb80b3afbdcadf43ffbe8234d51d3606fa1bcc7874d63d5c3b0343d48e36515dcb2b7beed925f366ad6e0f5663cd8b32d0dbf9f33648c1e2315bebfb3b15b0c44eb31db) 10141463 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1021 : ℕ := (Fold.box 18 0xcc9e7048fe6f432df7d80635ffbddcc79248d702b094dd6fe79c26dcaf769a4e38433bbaea5b364bfd2477493ad13734dffd6f335726d81436e92ceff3800cdef7f9742d26830034d93a7405ed37535beac80cf374fd2587408dd5c6b8901e011b805ce366776f2e380f974b)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1021 : Band 1021 row1021 := by
  apply Pure.certified (n:=8479185) (m:=8612737)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 8495185 (Fold.box 16 0x5c19577d732160b560ad60af731c60af77b469e7731d6e8680ec77bb5c1660b27c4e52e05c176e836e8069e7731b6e815c167c5473205c196e81858a80ec52e6731b65523bde7c58577f732377b76e8565505c1769eb69e75c1760b4731b77bd) 1300200 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8511185 (Fold.box 16 0xbc9cb368f867c5ccbc9abc9ed3a0ca62e605a10eea99ea9be16de168ca62bc9edcd4ca5daecbca6dc5d4d833ef32e5fdc131f86eb80eca62dcd0ef3be16db7fee16bc13eaa28e177cef9dcdbdcd4e16ac13cb36dca71c5d2ca67ca6fe167e60c) 2562624 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8527185 (Fold.box 17 0x8e77473a6b1712188a31accf8e95c7463aac574059aba8778ce9e94d06ee7a2121879e95c987627611d019e8bccfb67a5d388f97a65757295a93d0fa7bf5071e5ecd05f89e954e20e5e5d340997a64e26a95d7465497acc861a67e73889955dcab069efd667b) 3849645 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8543185 (Fold.box 17 0xc0d5d2ac76897863eca0562b835615b8afdc6b5cf7f7acff8ffda18ef57783ab8f6ae58d65002de7f81bbc5776504343d58664d57672cf75f21a659e3456f5a33a97618cd7d1e3e0727cfab12c57069a031609a1e6c7c0e623743a5af93c57263dfb561fbd7c) 5107314 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8559185 (Fold.box 18 0x7ab25aaa98ac65e63e7d009dd21862de0af187581cf458be9a6218887762b0a8be0dfd198ac460f637aaa9cae17d02df89c87535f8a6850223d7f862c2065189a262b188199dd3cc7e305f89e7cf8a142a77479f8c17752a0b027f4c5ef62874de266a7d01a064e8ac1a2fb7) 6381386 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8575185 (Fold.box 18 0x93c9a0a76acfc24f2c985f64a9da2b1273dca193625eea2b82c1e4a3d62987eabcee53c2a3db66f2c94e52385e93d265cf79ab5a6ab29cf4ab419986a66f3aa2b8eaf5e9ab1e33969cf8e6aa9985667d128bcd24f6a92afe6f5d973f665f8a2ad28ac4998426619a4fb6a651) 7658888 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8591185 (Fold.box 18 0xabafa77bcc29caa5aeaf23abc72b975edc94b734e8589b2a73217fbe04edccbc4da2c599c848ee0ffadef6b7ddb3b12ceccb0562c5c2b96930f26b3bcee10bb859f0a6db3bda8588b96cec131b5edae13aa291ab396a9746ca6ab290ae0e8c044afc98b5f8edc7dbce370a7d) 8909572 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 8607185 (Fold.box 18 0xc267ed72bda78b051dccad32e0dd27375746d278af29bccc7f77d6d4bdf4554db92b207ee024b4e0dc5cbf1bd6c82332525ca77b3bead267b5c6ac70db5732d7067777cc9542d75ad148f0e70ceeb349c2bcb3f00d7c94472551d01a35713d82036520d80d7498eda6cf60d3) 10149723 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def row1030 : ℕ := (Fold.box 18 0xd19c3467ed590b4627da9234648d873795bfd39bb5241d38f36e1dd48e35e2ddb7f3b182e087b9dbde580785eacf9df5a4dc7ab74a56c7c1b5e3fbda9f1a9bd784f7e02c79877624c3b7f3a54dd7c76e2ac6a5b7670e56ef2aa7c8aaf5658dba474253e558b467ecea0b6237)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1030 : Band 1030 row1030 := by
  apply Pure.certified (n:=9759483) (m:=9913175)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 9775483 (Fold.box 15 0x9015401aa03d407e01b50260025009c815801ec055409a011602e6045c08c013401bc05e407b815b036804580bd013a022c01cc07880f401da02d809a80b50132046c09b813902b2034c07a811901f2045809900db026604ec0a) 1092998 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 9791483 (Fold.box 16 0xb7e0a7ebb7e3a3e8c3ecb7e497e4afe8bfedbbe58ff5b3e7a7eba3efafe6afe7bfe7afe6dbe6b3e9b7ebc7ec9febbfe5b3ecbfe98bef87f2a7e3b3e383ecc7e1bbe19fe9b7edcbeaa3eed7e3b7e5b7e093efa7f2cfdfabe99fe6b3f0b7e5dfdf) 2189197 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 9807483 (Fold.box 17 0x87ce44e662f3af7a895cf3feb1ef39179f8bd4c2e8dd75b07a387cf44e5e0f4903aa91ce44e5e773f1f9483dac5ebdff410fab7fd743ead977ceba485ca46e419f632b9489ce3beb607671fab81d24fe5e4f290b9f79d4c9e52672903a581ccc5e8a174d1fad) 3314288 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 9823483 (Fold.box 17 0xb19d59cd2de6b4b43b9a655d1ea661871eb7a1dec86b6536f2ba9a858ce6c6758316c19560c5b2e657732b5a25dcfa9e854f5fb39a5acf2569f3f44b197dfc6a76698b21b1a0d3cf6be957745a3aae2cfefe5d5b429fa8dcce74e195744a99f5bceec6836f50) 4420277 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 9839483 (Fold.box 17 0xd76071a778d4daaa7ed526bae73d6dda96e5576fadf7523d289d560f2a536d69ee68f3467a9c3d559d697d76c70b073d81aacce34df1aa6fd919ea9d957fa9b31567de9cd764e8aeba51fcac1cb6afba7fb537b2b5d35570aebfd03a6c5dd4cf0acb6d6dbecf) 5512151 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 9855483 (Fold.box 18 0x7f88a31c6877d5fe018a8120214817a231e58585e06238479235bf837d219f2818564da38e79639d19476641bd7d9260a31817b21de88977a29df738a211bf837e23dc4797ee31ee7996df21a8483e1a1e788f23a078b7ca0215817b20a2a94761f22d8970221f08380e1621) 6577916 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 9871483 (Fold.box 18 0x994aa65499b4d261109e5125d379940698ea955fe516e9c3f690e59d3fa7d019f3eab0b4a83beacbaa846e90fb994ea6d439251e61459f42a7d13855f651259c42e90f89242a812d8d672552a9f42281248b61ea8f9a3432496b964967529ab3ea651a9f3b6694196532616a) 7673481 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 9887483 (Fold.box 18 0xb4fb2c43bb0122a844b60dab047ae04affc0b110eb451b1032e002ac156c82cb6fa7178ebd00307b5bc0def3e0a9212c83cae02eb849ad1b2cc2f962f29c4cb203eefe6a50c2d834a12debc03b8f8ed040a220ef421bbfcab043ae056d024be08aac4cb8f12c439ad11acc37) 8750927 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 9903483 (Fold.box 18 0xcab4f172bc5c9eff29d0b5f0b1cc7b0b56a4c6c971ef9c6bd33ec9c7bcf1f11ceadf7a49d4b2f764cd3c0746cdc1cff1b32bdcef131cbfddf2af7b1d46df70c9b6f46cbbcbf74ac0b4ed30b00ceb1f36f3bcc9356e1d4abf0334bfcab1b2ed2c470b19d19fb1728c3c731f2a) 9869193 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1031 : ℕ := (Fold.box 18 0xd14ef9348cf4c74930dbf136c04d816b4935d135721a2cc6c325fed23b74ce6c95e777aed530f160ed538b5cd6d33236c5bdc20b8742df023700fda12b3d1ee0ee34542e4fcb8771d734329efd152f644fd04cf58d3d33a350a5dceb77021e5cc78b9bcd56f6c61da0276c03)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1031 : Band 1031 row1031 := by
  apply Pure.certified (n:=9913171) (m:=10069285)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 9929171 (Fold.box 15 0xd4b999ae764e27bb5397a333365a9685eaec56373de8ca5792b7276452b7bd14fc2a95dfa1f9d9799b6f4452bdc4fb89f6f44cad6c4f76a72d4d56acccdd7a2ef45d6abbd1ba97e763d6ac8dd34aef13dcadea5774aee76652b8) 1082095 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 9945171 (Fold.box 16 0xc4d1b512a93ec4d1b124bcf0a947b8f9997b89bab115c8bca94495959d709d72b50c8db1b507ccb3ad2cb904c0daa554c8bbd098c0da8db5bcefad34cca9a54fc8beb8ffa945b8fdb516d48f9d7099889d70c4c7b124b8fba942b8fca93ca940) 2181509 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 9961171 (Fold.box 17 0x85bfc4d39e7af0f6d7be9c0e75e7c70b6f6e1fbdece1ea3174681c9bcf4de7a6f7c389a5370e9ef9327057ddac5d025d98fbb89960c5d1a2e80e02d8d9644d2e657d0b6889adc0e7616e3135089abc9c0de7a6fbb483b944d3a0f132ada77f840e6216c7077e) 3254106 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 9977171 (Fold.box 17 0xaeea5c59a942769989f3256762a3f3715c9b364e95ecb1959eaace6d66fe74c559c3b4c34c9e6dacd851ba50ede51311ef59cac6755b61abb9f461abaabd967f58896d67b8b754822f26b59e0a908da69e9c034a1faed7da626cb3b8502a1216042a9c1159d1) 4334939 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 9993171 (Fold.box 18 0x6cfc1cb696afbdb3f767159a4366aff9d3376611580c96cf4dac1e6a051afdb5d461b7b16a0a180c072d59cf776afddc78b7bae1c37573dd5b3fa6911d907773d6dbbba886b9aff273d8dbbb673d59bfa266221b4066a01da0396afcdbbb873d31cf5f6422de2e26afc9a047) 5378008 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10009171 (Fold.box 18 0x7e92229357b97e11c27a9fe09d2807e615a57a955daab807edeaa77d8f209c06de360da883709ea488565a11e57f81a2d269320615868a55602237f8ae01cc8761619839dea611a78c44a0dc883775fe2a7d9420de783691f2478175221578e34238e08077a34f18175601fa) 6448475 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10025171 (Fold.box 18 0x98e7e9a5594f3e63ae930165fa29ad36734793f062c9995f4234c599d765baf854c6637a98e52384e9fbba6ba09017286e0a98fe57d9a4aa263ac9ada24fd39fc36678db458686b2a1b925bcf95ff25fb29115a67a29ad1a53d093fd686c2a695e9a6a9012e8ac598dda5f9d) 7561052 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10041171 (Fold.box 18 0xae54af3f0a86deb57cb0382b553b0402bd4bad4227e63ad536962cad50abd149da42c4deae5128e04b42f2d4cca969ed4cbbb16ec107b8242bd45b61e2ad4fba0f2a9c6cbb86efe0b34169a21aa72ebd33ab616b972b03f2ad69aa62ed4acbdf5af7e9a57f6d8b0ad512c100) 8652037 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10057171 (Fold.box 18 0xc3b7b459bbdd1f16b3c59bf2de0c4ab2ff69c2a52dbb9bfcc2f382bcdf312a4b6ebb31c4c5a72e391c7a0f2677c1b871acacd90735b3cc8fb2262ce6c6fefbd25db0b00de30f39c4c5ba2ebcac4b2f0718bddab1aaec3b16ff14ca78f2e1cd64374993b9eab2a5bc2b4b2239) 9731244 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1032 : ℕ := (Fold.box 18 0xd98d3211bd5c377d82e810f6661d89636678da8a7850cd3dff721fd1c575350dc8973fc3cef6b622edc7ef4780d2ddb30cad9a036658e245f66afdd78f6257d6a074b4cd0e33533cce0476a48d6a3f6680cef9f7d60e33af479ecff5f628ed4c5b3437ce06f4792d2d2f37d3)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1032 : Band 1032 row1032 := by
  apply Pure.certified (n:=10069281) (m:=10227851)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 10085281 (Fold.box 15 0x9b1d45beaa860f2d9357446c97e4d5aaa183cf83b64d68ba545cf26ad1747c1745cee8ad16eba25d162c98dd0ed16b64d32695933a2e526bac97e8b58ba1a2daaa75170c9a9363ec97d54eba2926b68b75931b26d26c68b7be0c) 1086093 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10101281 (Fold.box 16 0xa2bda2c1b23cbde3cd6cae60b61fc1c2aa81bde5c984d9008f62b622b249aa84933c9b04b249a2bfbde2d148ae65ba01ba04b245ba059ee6934893409ee5ba0a9ee1b248a6a0b23fa6a9b23ec1bcb23fba06aa7eb9fba2c4a2c9a2c1a2c0879e) 2145821 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10117281 (Fold.box 17 0x858d41d124c670f1083b5c0db1ff2716cd859342cd66b81227362c045b120ea8fbb379f0ba15625d2f7cb8b65c5b72165b0b2f7fcdc6a9206eeff8a78073b0a5f75d1aad79f643c39e0250f077ddbc1d263d11036e8f44c3bf9e7f2f7d17dd9bdf2a1dfad4ee) 3213618 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10133281 (Fold.box 17 0xae15d802ee6d16bb7b5e4d70d6a9015c4ab00857112eec16fa398cbd618ecfaf31bea2794f506d7674122ac345be8ee6c567d2bba35ec96df1767bd9ea1d421291c367e0a848d618e89fd7ef9a664d616b05c9547eaa4a5dce6a8f34505ae1857ffeb0a93192) 4278869 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10149281 (Fold.box 17 0xced86393388b1cc0ef1a06c3f34325bca5da6cf20b771c5c467c142711379813a934cec8e9533a78799c3de4cf307b9fc1b8beebcf78ccfb6e9a944cecbec36efda9c837d686ee2df4ab5cc08cedaf01ab9ff3b0ffcee5ee2ef3b61a937d2b46c3ab528376f2) 5359135 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10165281 (Fold.box 18 0x7e831ee7f8267233f193bee1cbb7d8ea1cd58825e15208175a249b73de6247d8cfb9f62777bea05808a1adfdcf7f81205da8b0de01dc8cfda30258c076059a7d862058076cc20d787aa6224757d8a21cd678bda18ec8a1de112f7c9ce0d61825b9fddc7e83dfde07d8d1db00) 6423963 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10181281 (Fold.box 18 0x977c233a4959c280c9a9d5e751692afa71589d46e6d7d9a6de887e8be126d7ca6e9e42fc90b7646ce9978e61af94a165a5fa02ee65bfa5f5e902fa313e52728fc5a61b292a6269a88fc6e7522949767ce38ed5678f79e492527e90c7a61e69872243028fcd6563c92ae242b8) 7488068 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10197281 (Fold.box 18 0xb069e8be2ac9e2c9aabd032c97bab9d6cd66ad936cd60ae906d90ca6b9ebe0bba172a2dda8b069b32ae90eae65ac9969013b35bec1cab82dee490b360aa2feaa9e2a2e7a5d3aaadca7bfad132a7c3ec99aa0176d12db9226b263a3f4ac974ae8028436a2062b9faa2fb68f71) 8516105 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10213281 (Fold.box 18 0xc29bac928c67871643d3fd71dbbc7617162ec2a43294ac2ab32d4cb8eb7124fcd3def71cbdc130a3ec95ff0e24bfbfedcacc58cf160ccc49725acca5a70692c198afed2bccf2fb4abae672573bdc9b1a06bbdb3256dcd3e2f750baeeb255ec1a6ac552b8fff02bebdcb2e786) 9564191 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1033 : ℕ := (Fold.box 18 0xd63936816de9a749dfda0377724d17fb6090dde9f7010deb1f10d1daf43771adebc78a43d813723c3d72237ed4ce9c73312d35875122d176b58e3daf675c7ed816f421ce56eb9ccfd92175536c9dc75180cbd2b63d5e65b732a7e0b63606ebd92b6bd6d35d35917d36539941)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1033 : Band 1033 row1033 := by
  apply Pure.certified (n:=10227849) (m:=10388917)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 10243849 (Fold.box 15 0x98bb5f45abb6ae7a05d5f52be8e348afa39c62be9c889b7515006816dba4897b5006a006714a05d6e8edd1df7898bf4fff574d030728f501338c5400e51940ca4465ba8a800d5cea02488bc68d40be25c4c5cb7435f56fbb57d4) 1047866 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10259849 (Fold.box 16 0x989baf7e8952baf8aba9a7e6a7dfbafbb34ec66798a190f6abb6af7ea7d9bec6b34ca7dfa7dfbec1af79b722abb0abb4a7e1af7bb72b9c709c69abb3d1d3a40cca3ca04494cbbaf4a4138d20bec2858abec5bebb90f9a037abb0c290b723b353) 2115531 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10275849 (Fold.box 17 0x7fb0449d5d0fb1283856a42b6e0672ff8290d9c77d1fed2e8817a03c0cee0e0b16527a00ba255e803165179fdbfdc9d8c8fba37dd0c0ce9fef8f7ca7fb0c3aa64b2303348d15c2b5dd8af0ae47fb5bc0662c98d57c92c543ab5ba3516367dd0486ee068d0eb0) 3186454 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10291849 (Fold.box 17 0xa799db6a2782b661aab6bd5b7ab5435ab1c7f5de4a2a60b2ce6b302d79bec4757557a5b44c32aada180b6986455b6e80014f3ca004d6a86c49f4b62a798d2ddf092b7539b314d983659dd69e9af35cff9af9cb254bbe7a579f64aa369d0a79dda7b6adc3661c) 4240065 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10307849 (Fold.box 17 0xdad4f13bb178f9f06d70e6c7c76b6baa63f7657601b5c338bc2d8f4eb88363d1df94d1575e38f63c9c136c4066b8834553938bcd8f6c7977ac7a2a9d33c68aff9961d048e469ef5471795a69ed342e6bdbbf1f8060e6506a986dad7b5b5cd8fef5af731bbd65) 5286293 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10323849 (Fold.box 18 0x851760ce77c849fdbc83351fdb57e79e0ce5935fa45e4805c9d3bf8427a090987f0e2b5880585d79b7b9fe10c477cb5f9e47aa91d3f37b9ea146282495f9cd7c901eabb8bcc60ce08618210ab77c8e0cec79bbdd0028f90de6ac8e9f1f25d7215e0cd87f68601a07f6fa1fe7) 6327909 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10339849 (Fold.box 18 0x98f3654c791522459e98f5e679e970fe63e9a557a9ce9970f22ac39ada663d39cbfa77029526639f89436267c691546458c933fe3a178f7a6587b95332493f9618a41bca371260199dbce588c8ab3660268d97e417ea27ba26faa36d6588086e4663d88f7be54d89259a6f58) 7375743 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10355849 (Fold.box 18 0xaeab2be86a7092a7d2aeaced15da5396be8fba1d6d58facc627a16adbc6baafb3682c28ca8fa28946aadeebea7a528281fda713690f3a531ab6e7aaea694caaea5281f2b745ab6f7b4666b6f39f78ebacba44169c21b832a6ebdb7412a40598d46be82a716ab70ca7206d919) 8416077 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10371849 (Fold.box 18 0xbfa2f062fbe9a2facdc72ff1907bbd9f0dc1ccf932886c4572c584c63ff2081ca0832c23bea96d0eebcc7b247abad76d4f5b9ee6fa8bb8fdef700c36e2fa9bc3626e3fccfc972fa3c199b09ecb43730271bae2301f4ced36c940cfc4f0613aca17153dbbd4f063ebaec7284d) 9479009 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 10387849 (Fold.box 18 0xd457b6090dad77461cda0377724d08ef6090dc0876c4ddeb1f0d0eda0377357daf978680d722b23c3d44ff774ece9c72b8cd176f5122d085f515dda05b5c7ed63573a96e47df990cd73ff4db0c70a35180cbd2b5c4fe56ab275eded4b58e8bca1f6450d35d35554d36538df8) 10518038 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
section
namespace SignedReflection.Reciprocal.Micro.Joint.Seq
def row1050 : ℕ := (Fold.box 18 0xd7dbba859e211f62abd20ab282ede69739bad7d875fceccfc359e7da2274dd2dcf774540d66973f8de380f6870dfdaf4855dcfbf6df9e169b5c8dd7dcb6817d734bab2ad88fb6e18dac9f8272d4ea37c7fd8b0b5f5cdd0035c71d891373bfd66f359a5db80f6e52ce77f2e38)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1050 : Band 1050 row1050 := by
  apply Pure.certified (n:=13339629) (m:=13549701)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 13355629 (Fold.box 15 0x75233091ec1435b8c98f60a1ad3d82a9d93c52324cc229268de95ec131c8984af5fa789c6497b010d6203737a59e24de8e035c06d9846f5fda5c4c257b033c49d493d81a9deea4649d406f6974d2ea036c64a80db0d6a037c35b) 815691 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13371629 (Fold.box 16 0x83b295438c7d954489937516898f80c886a79b2183b7a3e6a3e26f397802751089936f39983583b87dd88f6483b477ff954877fd7dda7514954295406c4c983280c8a0fc751386a2983677ff86a9722975167af0869e7ddc954586a1899286a2) 1646909 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13387629 (Fold.box 16 0xccbbe9fdd587de4fbb3fb55ecfaec6e6be2becefbb3bde53e42aa0e5be21b844be2ab26cd87bbe27c9cdc9d2ccbfbe1ef5b3b844be22bb33d29cdb5ea6bcde4fc110f2cbb847c6eae719bb32cfb5a9adbb35c6e5db58af87d29fc9d3c116c112) 2468908 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13403629 (Fold.box 17 0x8961cfa7248a11e8174f7be1ee029301427f2ec6e7df6db1e8590b8bb30e1faafe4c82193d62642dd12c68960410b9fcb507119dddc108a027f0fd2867c49145d989216c7f2bceef9f6c904319ddc41c421fcef2a0809ec280a313ef58f8392c6271fcbaf883) 3298078 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13419629 (Fold.box 17 0xac5adc0a2bd335e9d97f0ca8168e753e75a0b1d6ef2771958ceb5264a7daa5bd32c0a0b24a7fae0396175a7f94e2928e6b472fb819533fa94374732a68bdc05e53f161889f3a5b5266b594737b98c5340eb759443b9c4e50582c2f74154a3a15a8d694473b8d) 4094125 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13435629 (Fold.box 17 0xc5186cc7348e9a762b681d627337497e80c3a06a952f15b98d7d3b5d9c5b317778a0bdcddf9ab4331a46ad0badee5f316d8169d81de1cd31a197e82d0c16e372eb4faa4ebf3fe9e02eb6b8457dc7c6114748e96fe6bdc8e28932bc3844bc68eeb4a71459816a) 4904902 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13451629 (Fold.box 17 0xe39efe397d47bdbb9d50ae4b13b167ad08e2277a93365a9f5e2f80d6edabbd09c151e39a6ede7da5df5d3ef41ef9e7bcfdcd02fde9756d79a0dc44df0bcfe35376dbd5ece7f2763b35fb9d2d8f531f1127d475b5ade509f286fa5d9c445e22e7cbd39a15b5c3) 5719954 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13467629 (Fold.box 18 0x8054e4a3689cea2d087a7ddd87984b25ea05828062d177b3aa18bb8e2c9f2968853dfb648051df8798a8ae32d184b220711885321887906220fc6827fe04318856e38bb81bca12e886d9e1bb57ed7a1e5989d7e09fd87a0604188050218868059207118283e3b8e833bdfe5f) 6519173 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13483629 (Fold.box 18 0x9048e95a09795e5b728ecba2f7f990162cbc8e1aa69ff8d5c24fd79ed962f849a75635698f8ce4c9696dee670a99ba649cb9b2f655729f9d258499047646e799be68cd89324a471b9b28252cf8f85a66dd96e4649ce984de46d091b7e55719279e46e394a4e86fa93e963b4b) 7333792 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13499629 (Fold.box 18 0x9e0cad844ac97aac939f7426971abd5a752da0efe9b429e0529845ad5627ad7a8f1a80bca31be868aa55bea0feabd5e923aac9129811b046a8c70a31ca8f58a83b2d548a486e89bfabd0e95759bd62a69ba9b9a7546ab2328c59a26169ddfa0f6a8988a8ecabb23a266a7258) 8146733 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13515629 (Fold.box 18 0xb24eb1509c020ae959b46f2a635b8dbeb4dab0daad809ab0aac693bb15eb79eb8dcab7b9b24dacbfeb82bee0abb994acf02bea72dd86c3166d1e5b532ecf03b82671da2b8c92d21abb02adae9ad336ec10b8322b4eec01e6cee8b3046e354b19aacc19b8d72ec55ac87aac3a) 8944649 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13531629 (Fold.box 18 0xc2edb54a1d178b2329c22a2d759cba5ef18ec007b1d69bc62b149fc75eefcfec750aeea5c45eb0e7acf4bf260bcc5eb0bb6cdd43315acded71745c5d1f0bb7c97e75a56c7f63230acd13b28f5bd1973454c5ed308c2caf570e80c3a372008c2f2b145dc97632909bafbaeeb6) 9751249 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13547629 (Fold.box 18 0xd5b179fb0e15935a02d09931f85db8673111d4f575a08cb8ab5704d8b0f4246da14736d1d4f7f3caadfe535fc7de6974572dc4336550e0b0f53e4d66b35c8bd5c3399d8d66575fa9d7e6f6e3dcfdcf73d6d5cdb56b3da1d34e02d666f6833d444f50fcdac8362c6cb94f258f) 10548640 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1051 : ℕ := (Fold.box 18 0xd6bbb4405de87b57bdf1e9f43efdc5479135d8d137d11ddde35546d30ef88d5d53ef99d5d5f139f65da41b65ecdbb0b7fd0dff836ebadba635abae0bb36033e0b8b5ac5d48df6625da3276eb8d260b46bcd3c8f7a50ddd3368ecdc707383ed32135ac7dbb5b79f1db04f773e)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1051 : Band 1051 row1051 := by
  apply Pure.certified (n:=13549697) (m:=13763077)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 13565697 (Fold.box 15 0x67caf22a12736c6acf914c640ad0b96d8d204de454af579152bd1b63c24f791542e5e4536c69baecf96127bf6d849f14c2409bc8b849d14c9fb6bf6d849cfdb19f236c695ed093a6eb31027edd204e29845318a60c40a57acaf4) 807401 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13581697 (Fold.box 16 0x900a81a579027621a159901176289b957901876d81a998b681a48a4e79017be881a792f595cd7ec481ac7be37be8848981a97ec5876f733f79048d318a4a8a4c6d818a4a7be17be27ecd900c901078fd876a790876268a4c92f2733e8a4f98b2) 1625662 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13597697 (Fold.box 16 0xd231c3ceb84bb84bec23d51aa9ebe37ec0e8d238be0fe37fb285dad6c98ccc71c0eeddbdd235be0bc3d3be0ac993c0efc0f0c0ebc6b6be0ad7eec998c3d0c6b4a9ebc0f0b568bb27afb0d230cf57b844cf54b56ec6b0c0f1cf5ab846cf57d23a) 2438569 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13613697 (Fold.box 17 0x8d0342e860bc0fd3c9e4943a45e3812b51800dc233a33f91734800ac8aa211871ce3818047f4639d4ebff88b2c2e6a060d0e807ea2bde0622cd05dc8a22417c20bcb030873203f51de37cfd3b78e145c8dfa9b02f787453f50a0bc8f78b874740bee34150bb0) 3258626 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13629697 (Fold.box 17 0xab24558fa9587369ec398d08ee564b64b99f9ed36b6b2394dbba279dee729589678099e5592ba8feb33bda56554d62844f42269cc4cc396b24936a4af7054dae9b414ac5958fd08a27e7536a19e30d9deea10f534fa843cacae7e953c6ba9b74cf12c393564c) 4065990 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13645697 (Fold.box 17 0xd067e32dafcb77b69e321dd74ee59fa984bf25e3e6f305d8fa9c2016f62b1961b4e5b96dea5e2f71d75abc93ae608708298413bc4c5bfdf419f6ff7d34468eb324db8417b23a604e6fc937e4ab96c6bc9b24e78ca0d1d35a8f6f6f98137cd8b5cb5352e589e5) 4866574 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13661697 (Fold.box 18 0x75cd5ce91717bdc020842d5ba8a6d2a5dfeb72e65cbbc7a165da1a6c741ff6472341ff576d2d5dfdf6c7d1b78575cb5d16573a19d16170c25c3007acfdb78b773bdd45975c95c0386d279c8cd6f519c3016b06de58d745c1ce7b79601a0a36de75c31173a79c5dc78ad1d179) 5672838 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13677697 (Fold.box 18 0x863e6105581ecdf95093e75f6967e5262767835760d808b3e61bde7b77246e07f122411b7e556190f7f131f949863c613298637a1601813360d588bf7deb0389d1e1341858360d6c7e4fa1bb97ce69fc31789be27518584207ab89d11e2678134607b18586a07a089d520d85) 6482430 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13693697 (Fold.box 18 0x96aa6497493c623ddca5c1e3dfd8e0766bf495e8260549af3a661f8907e7a4a8ec727d168d53a69099035a3af79260651ff98c8257b292566602d9c63a354395f5640f4925d24c408ebca54d68f76a43978e07e5d9593cbe4f0f9a3d21e5f95e9651f396aa240bd948a646a4) 7283764 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13709697 (Fold.box 18 0xa4eda7faaa70827c9fb572279e49fdc2a7dba374ea7a6a936e969e98b82c19b9d0babbdb9f27aad82a4e4a8521a37e29c2aab5329c2aa15069939afa526b76a937271729fea68b02a1fde994a9fde6825a9d016a20da4ea68dd2a880a5ffca37669393a5a3e8dc1a5a828df3) 8081250 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13725697 (Fold.box 18 0xb6066b5ceb820ec105c964ac122b261ee966b48deec0abbbcad54ea9d1f05ffad6df0ba0af8aefd48b5472c0f4b329ee63ebafead800b1b3ecf60bd2eaafdabc742ad4baf966cc8db2602dad6acb12c999abf76e94ab496acc82b99a2906db3226cc92b7732cc72b6c0ec9c8) 8888067 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13741697 (Fold.box 18 0xc4416fa1dcc0d6f9f0d79f6e8fcc2bff2adec15cb221ecb64f05b0bd083338ebf37f4ff0c20b74748c65b310a7c4f3f1f2ccaa671f25c2c770b27c9fdaff8cd0616f74cbaf9b1690c64cf0e14b980effadbdc1b19aec66031681c71eee2f8c213b0b30c4f871f00c5b2b0866) 9675753 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13757697 (Fold.box 18 0xd3e4b38a9dbb0b46b3eb8632d37d6a67802bd5fa36382d99bb443ccb3fb7aa2cedb385f4d0f8f88add82074c5dd49736ec6dc6b75802d5427412bdbc2f54d7dbc073b88cd7474f6dd6a5b5800ced3f3889ce1af5dead990b4c86d77832734ce28f49bdd77335d8bd60cb5801) 10498940 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1052 : ℕ := (Fold.box 18 0xdea677a7dd576b6c57d90078025db1a76123e4fff5e05dc7a35048df6b37d39dea9393f4d626f5df6d63436f3dd41d3398ddc73f3998d78e366f3d083b3f1cdd4df47c1da5e793ece01135076dbd5f8e4de232369c9d138793f1e0bf77d2ddbda358b2d57878889e93bf4228)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1052 : Band 1052 row1052 := by
  apply Pure.certified (n:=13763073) (m:=13979815)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 13779073 (Fold.box 15 0x9ef0cc5d82241497739051ddcf38c5718ccc55af744208deeee6e4e7c9d16634cc5e4e8c41f8840e325dcf3b9f6bdf3295dcfb3169946ee79af8442071913292210be7599473289af846f57187272e37db5f2773d052a4e6c421) 779739 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13795073 (Fold.box 16 0x99327cd16ea5882d79fd90ab717e77288dd663487cd38b02965b7fa790b3965f772668f68dde8280882c68fe7a00772a74508dde7a016e9e8b0379ff827d93838557965a85588b02965c882f717b882e79fb882c90b47faa882d8b0299318b05) 1613040 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13811073 (Fold.box 16 0xcf01b575b572c950c39fd1ceb2a1c949d778a740b577c67be2d2bb20cf01d1d8b5749ec5c957c0ced4a3b575afcfafcebb1dcc2cafd0a198d77aafceafcdc952c3a5d4a8cefac67be2d3cc27afc9cefbbb1ec3a5cc2dcc21c3a6d779ee27c67e) 2404740 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13827073 (Fold.box 17 0x869dc074e039efc3a83c0c34ce03a70a578c433ac85d666f69193593cece1a7512e579d7ba13a03cf0fff8804bceb9d668f3af82543fc51d66adcfe94c0bacd1ed0312db869846d7625b6ff0c8db2434cddc0912dc8692c40061a76f961896cc1e3669bd04b6) 3204104 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13843073 (Fold.box 17 0xa4474e9527a4d3a62a00152d62a1df3d2faf93c8e9263b12f14b5404de06a2135c5b9a55499e285c350faa44449a2a7a4131d59d2bd5a9652bd1b22af984c75a69515c4ea9ea52246a7a956a2b53fd38c65e0161f6a9e45220aa7bd31e1a442d221ee06731e9) 3993900 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13859073 (Fold.box 17 0xc78ddeceedfe9896ac1e06697b295180ecd44257b9eeb2b7e17d887e03774b67a2eabc335705312db8c3cc789d8736da3564a1b52763c5ed48b5937d00ce0372f6758f19c8f661a9b34c391e6d00f65e4edfd59a68ca595ed433a7f80e6bc3fe25b7623b72d3) 4791500 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13875073 (Fold.box 17 0xeacaf3f2b8369bef7df78f292f8ecdbc1ff4ad6a0d7781db0d4f4b8f1213c1d3e3bddc9de73ab7dffca3ee252e5d6b726ba577d6fb74b034af5a282fbbdec31f7825e680ef0671de7b66bde04f4b4761a75095e684f0686fbe38f0db3a7d9d8f2917c7b3ab33) 5580990 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13891073 (Fold.box 18 0x86fee162f82bae028b82099ffcb84db202828ca49ebc881515f4688a8d6135a864ee24817c63ddade80a5210a280a55ddc07dc9dd2857afae0de077739d8048bf39f45e7dcd627448a84a0dde815ce2cde886de10bc798fa274989cd5f74b82c6e028179982137c8b43deec7) 6379712 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13907073 (Fold.box 18 0x97dee64ef8eaee352b9235a4bbb9183240629e38a2c7890c9635189a05659aa9512e70718b27e23fe901d248e29185610608ea9e21458b26e5f708907a1e549ab7a323e90156760499fca542e9188e6abe9731e516c89bba6d9999f96352b972ae3ac18b2c24e8c9b6fe29d7) 7182512 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13923073 (Fold.box 18 0xa7516b0c59d6e27e33a30fa91f3a1a9e83ccadab2757ea0efa868dacfae9fe3a31e6b9799e1de61cba25ea91eaa1abe5c369cb564e359ed069d3d992e661bca9772700b9ed4eb3cfa8bb675e3a1af2ab58ac42a8f3999e2ab3d3a69d283d2a751a788ea0f0e8f27ac4a66204) 7993620 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13939073 (Fold.box 18 0xb773ae077ab756c458b766edae7b54d6b64cb8306b337b1c52b90ebb02ac9fbb55b2ebf6ab71eaac0b1196ccd3aeffe99f1ae3ea945cae3e2ccf0a735aad7fbb002aaf7b05eef189b55c2bed7b607af71dbd17ec758a6836f18eb557acf94b8daeb0aead916e085bf3b69a21) 8763626 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13955073 (Fold.box 18 0xc62a72688bb9370a66c34fb1b62c350afc60cb1c6e879c1e2f01eccb20f1010c4c5b2135be5daee03c08371017c405ad1ffc1dcad4d4c1dd30a99b538ae859c79d6dd6bbfc8f23fdc62d6f14dc6d8f2c5bcb1b3189fb96e72f34c4c271008c5772ee5abcfbf20fecea52da96) 9542843 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 13971073 (Fold.box 18 0xd429766e9cdc5b505fd20275e95d2037452bdbe8f3f41d41633184d7ba35345d6f836a00cd0ff3c66cdd034549cdd231ac9d40ff2338cfdd33fcbc8d2b25f0d59cf1b01cf2e76194d860331b2d371f6cbdda8134839c8d4769fdd6f575339cff732bf2cc6175bc9df71f2bc8) 10323344 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
def row1053 : ℕ := (Fold.box 18 0xceaab9672d915b69d8d705b5ec7e176b69e3db32345d8d2d276191de9a35bf5dc92f4b93d21fb7aa4d70d31989d9c83a3f1db4036f71e7a0748ccd6503885dd6fef7d5ed43eb61a3dc97f9c02d91f374fed9ccb6452d6f634310d87475c43ddedf6a0de0b974df7d910b53cd)
set_option maxRecDepth 88000 in
set_option maxHeartbeats 450000000 in
theorem band1053 : Band 1053 row1053 := by
  apply Pure.certified (n:=13979809) (m:=14199965)
  simp only [Pure.valid,Bool.and_eq_true]
  refine ⟨by decide +kernel,?_⟩
  refine Pure.extend 13995809 (Fold.box 15 0x596f0c3da8ebd76596ac93e885404475611769bf44b74649cdf95bf1c048649b011a2ee3d7b7af2d45e2ef431175651776025272175652dcdebe3aafa7a74f62453510c8bb6d465bf04b7180871775a8d48a97af4b2d9925b7e4) 764038 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 14011809 (Fold.box 16 0x6756807a6fbd7812754872849c697ae17daf7ae361c88e70727e7814834383476757834388d96fbd7daf7adf913d86107daf860f86146fb47db283476cf06cf1a1fd99a0807c86168e6c78186fb488db860d86117ae38e72807b5c2c7adf8342) 1548675 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 14027809 (Fold.box 16 0xaa42c09eb2a7b2a1cbb9bb01dc8ac097b2aabb06a1ead15cad0dafd9c8f6c0a0afd7c09acbc6ad16bb05bdcad6f0bb0bc630b843c635b569b2aac0a1b2a8b572d9c2ce9cbdd5c0a5bb0bbb05afd5c8fcd6eac8fdc363cbcccbc3a1e2bdcbc62f) 2341744 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 14043809 (Fold.box 17 0x7528c458deafeed1e847fbcad622eb00a67c25bb4a1da3b00b57abbbbfa206e6f58b6f984457e1d3cea5c7d8a40dae1224fde37d8dc0dd9eb1cf578795cc0de5d4b8fddc8a1fc50f6015b06467ef1c3a4dcf13037988b3c02c6179b14368484b7ca1dfdb142b) 3119627 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 14059809 (Fold.box 17 0x8ccd57d0e6af33570a04fce102a8713b0fa47a493265a2d358e9c1cca9429d1b40a58f95545668c7f24c59693d027697a73ddca5e24cafa5a613b0197f6518ee5fcf3dd4a755550e2762f40af9c26d45525a2732c3a8b0cf796814f51669c28c7c8a5a3d4bcd) 3884391 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 14075809 (Fold.box 17 0xae25ebf73068b6fc9b688dd58b2dcd6fdbc46eda8f2d4696794c19edb3fb012772a7ab5fe39eb1cfb56c9b7eae0d373e5b88e1ce2e5ca9ada2b7db1bc14e4506f04f7567c480e66c2f0717b0dbee25f72aeaa1678cca085f742eae38bbec30fd9d7ef0437dcc) 4672520 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 14091809 (Fold.box 17 0xce127e0138bc5b269da9eec9c7a7f1b53ee45a6b3634901a76bd937ed4a39707acf4d39e70cd380e99116dbfef0c93be07c5f2ee196f66359dbd0f4dbff7230759c9baccdeddf71338be1c070decd6eb6359ab997ee9f46f69b80c7c341e5c1e7b936fefacfb) 5455549 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 14107809 (Fold.box 18 0x74e5a323e7df2df7ba7c8f9f4f9838c5f50184325e44c78601ecbc7d3e9fd3d816f5e9f6785d205be7f5d5cb4e7f53602e88701205b98437e02e87c8f619097c8e205c07def5fd577be8a272782d0a02fb7f58df5137b269dc078388a0031800a1fab482205dbe57bda5f7d8) 6232048 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 14123809 (Fold.box 18 0x86e6269a28c7d245468e90234ac9851e34b494d062989884ce29aa8ff063a2b8ff9a378289ac645718d36602b28e8ee5074979f23d1d937363fd68c7c255f78bc9a4dc28a65e3a458ffce7778941fe26fc90a8229b286ebe1bba9426a48338f45a3d2c936fa1b988a64a29b2) 7019747 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 14139809 (Fold.box 18 0x977e698a69dc667c979dc62770ca838e7c9ca091660da98e4e6c0ba34c67440a2a4e77209831695a79f3063f8aa13a29b22a57327732a147674629c636a62c9bb0e92e79afde79e1a2a82a940a142e77319e7c26c129834e5e1ba149e7f859e7ba7cc8a4b925b359dc0e6103) 7805657 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 14155809 (Fold.box 18 0xa49daeb88afbbebee6afbbeae4cb6096c737b2872a32aa553ea613b11ceb107af13ab128a5516dd7bb07568a23afbb2d526b3436b97db49f69dd5aa32ad262a81f6cceaacf2eb96bb28b2eb90b0752b981b071aa091a6b668d11b07b2c75cacfcac1dbb339e9ac1ada3aa352) 8564576 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 14171809 (Fold.box 18 0xb31b31a75ba15afb9ebc276f08ac5e87012bc053ae565b5326e593c04a6e577c3162dd53b53071fb7bc2fec157bee9b226ac5346f372c3cdeeb1abc2231a23b7fdf1a2fbb707012cc3cab2001bef1ef8fbbeedee590b7f6edd19bd97706d5beed706dac73c2dcfcc1a52e854) 9345999 8000 (by decide) (by decide +kernel) ?_
  refine Pure.extend 14187809 (Fold.box 18 0xc50734ed8cb50b3585ccb1f3dbbd672b3851d0de71f4ac66df24fbd235b2d24d23f32a87c5bb35155c9f86f87dcec436f9ed19cb32dbd87af24ffcb4c356cbcb4ab490bcbfbb4097d0e3b67afcb5a3462dd029324fbc67031700c94ef32f4d028f3dfdd5b571f26ce0cb27bd) 10113901 8000 (by decide) (by decide +kernel) ?_
  decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Seq
end
