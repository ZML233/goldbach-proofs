import Conjectures.ArxivProblems.PointwiseLinear.LawTools

noncomputable section
open Filter
open scoped Classical
namespace Multi

/- Transference, after Hexagon 2612.03576v1, section 2. We average over the
origins of a single dyadic partition before imposing the interior restriction. -/
section
open MeasureTheory

namespace TransferCore

lemma grid_mono (b : ℕ) {j k : ℕ} (h : j ≤ k) : Grid b j ⊆ Grid b k := by
  intro n hn
  obtain ⟨l, hl, hx⟩ := Finset.mem_biUnion.mp hn
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr
    ((Finset.mem_range.mp hl).trans_le (Nat.succ_le_succ h)), hx⟩

lemma grid_level {b J n : ℕ} (hn : n ∈ Grid b J) :
    Nat.log 2 n ≤ J ∧ n < 2^(J+1) := by
  obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hn
  obtain ⟨k, hkb, rfl⟩ := Finset.mem_image.mp hk
  have hkb' := Finset.mem_range.mp hkb
  have ht : k * 2^j / b < 2^j := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm (2^j) b]
    exact Nat.mul_lt_mul_of_pos_right hkb' (by positivity)
  have hu : 2^j + k*2^j/b < 2^(j+1) := by rw [pow_succ]; omega
  have hj' : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact ⟨(Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) hu).le.trans hj',
    hu.trans_le (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hj'))⟩

lemma round_div {L b r : ℕ} (hb : 0 < b) (hr : r < L) :
    ∃ t < b, t*L/b ≤ r ∧ b * (r - t*L/b) ≤ L := by
  have hL : 0 < L := by omega
  let t := (b*(r+1)-1)/L
  have h₀ : 0 < b*(r+1) := by positivity
  have h₁ := Nat.div_mul_le_self (b*(r+1)-1) L
  change t*L ≤ _ at h₁
  have h₂ := Nat.lt_div_mul_add (a := b*(r+1)-1) hL
  change _ < t*L+L at h₂
  have h₃ := Nat.lt_mul_div_succ (t*L) hb
  refine ⟨t, (Nat.div_lt_iff_lt_mul hL).mpr ?_, ?_, ?_⟩
  · have h := Nat.mul_le_mul_left b hr
    rw [Nat.succ_eq_add_one] at h
    omega
  · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb, Nat.mul_comm (r+1) b]
    omega
  · rw [Nat.mul_sub]
    rw [Nat.mul_add, Nat.mul_one] at h₂ h₃
    omega

lemma grid_round {b J n : ℕ} (hb : 0 < b) (hn : 2^J ≤ n) :
    ∃ m ∈ Grid b (Nat.log 2 n), 2^J ≤ m ∧ m ≤ n ∧ b*(n-m) ≤ n := by
  let j := Nat.log 2 n
  have hL : 2^j ≤ n := Nat.pow_log_le_self 2 ((show 0 < (2:ℕ)^J by positivity).trans_le hn).ne'
  have hup : n < 2^j*2 := by
    simpa only [Nat.succ_eq_add_one, pow_succ] using Nat.lt_pow_succ_log_self (b:=2) (by decide) n
  have hJ : 2^J ≤ (2:ℕ)^j :=
    Nat.pow_le_pow_right (by decide) (Nat.le_log_of_pow_le (by decide) hn)
  obtain ⟨k,hk,hk₁,hk₂⟩ := round_div (L:=2^j) (r:=n-2^j) hb (by omega)
  refine ⟨2^j+k*2^j/b, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self _),
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩,
    hJ.trans (Nat.le_add_right _ _), by omega, ?_⟩
  rw [← Nat.sub_sub]
  exact hk₂.trans hL

def mean (u : ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, u i

lemma mean_close {u : ℕ → ℝ} (hu : ∀ i, |u i| ≤ 1) {m n b : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (hg : b*(n-m) ≤ n) {ε : ℝ} (hb : 1 ≤ (b:ℝ)*ε)
    (hε : 0 < ε) : |mean u n - mean u m| ≤ 2*ε := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hm.trans_le hmn
  have he : (n:ℝ)-m ≤ ε*n := by
    have hc : (b:ℝ)*((n:ℝ)-m) ≤ n := by
      simpa only [Nat.cast_mul, Nat.cast_sub hmn] using (show (↑(b*(n-m)):ℝ) ≤ ↑n by exact_mod_cast hg)
    have hmle : (m:ℝ) ≤ n := by exact_mod_cast hmn
    nlinarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hmle), mul_le_mul_of_nonneg_left hc hε.le]
  have heq (k : ℕ) : Finset.Icc 1 k = Finset.Ioc 0 k := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hsum (a k : ℕ) : |∑ i ∈ Finset.Ioc a k, u i| ≤ ((k-a:ℕ):ℝ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_card_nsmul (Finset.Ioc a k) (fun i => |u i|) 1 (fun i _ => hu i)
  have hm₁ := hsum 0 m
  have hn₁ := hsum m n
  rw [Nat.sub_zero] at hm₁
  rw [Nat.cast_sub hmn] at hn₁
  let s := ∑ i ∈ Finset.Ioc 0 m, u i
  let t := ∑ i ∈ Finset.Ioc m n, u i
  have hr : |s/(m:ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hm', div_le_iff₀ hm', one_mul]
    exact hm₁
  have hv : (n:ℝ) * (mean u n - mean u m) = t - ((n:ℝ)-m)*(s/(m:ℝ)) := by
    rw [mean, mean, heq, heq, ← Finset.sum_Ioc_consecutive u (Nat.zero_le m) hmn]
    change (n:ℝ) * ((n:ℝ)⁻¹ * (s+t) - (m:ℝ)⁻¹ * s) = _
    field_simp
    ring
  have hc : (m:ℝ) ≤ n := by exact_mod_cast hmn
  apply (mul_le_mul_iff_right₀ hn').mp
  calc
    _ = |t - ((n:ℝ)-m)*(s/(m:ℝ))| := by rw [← hv, abs_mul, abs_of_pos hn']
    _ ≤ |t| + |((n:ℝ)-m)*(s/(m:ℝ))| := abs_sub _ _
    _ ≤ (n-m:ℝ) + ((n:ℝ)-m)*1 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hc)]
      exact add_le_add hn₁ (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hc))
    _ ≤ _ := by linarith

def oscillates (ε : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ R : ℕ, ∃ m ≥ R, ∃ n ≥ R, 5*ε < |v m - v n|

lemma new_pair {u : ℕ → ℝ} (hu : ∀ i, |u i| ≤ 1) {b : ℕ} {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hscale : 1 ≤ (b:ℝ)*ε)
    (ho : oscillates ε (mean u)) (J : ℕ) :
    ∃ K ≥ J, ∃ a ∈ Grid b K, ∃ c ∈ Grid b K,
      2^(J+1) ≤ a ∧ a < c ∧ ε < |mean u a - mean u c| := by
  obtain ⟨m,hm,n,hn,hd⟩ := ho (2^(J+1))
  obtain ⟨a,ha,ha₁,ha₂,ha₃⟩ := grid_round hb hm
  obtain ⟨c,hc,hc₁,hc₂,hc₃⟩ := grid_round hb hn
  have hp : 0 < (2:ℕ)^(J+1) := by positivity
  have hma := mean_close hu (hp.trans_le ha₁) ha₂ ha₃ hscale hε
  have hnc := mean_close hu (hp.trans_le hc₁) hc₂ hc₃ hscale hε
  have hmid : ε < |mean u a - mean u c| := by
    linarith [abs_sub_le (mean u m) (mean u a) (mean u n),
      abs_sub_le (mean u a) (mean u c) (mean u n), abs_sub_comm (mean u c) (mean u n)]
  let K := max J (max (Nat.log 2 m) (Nat.log 2 n))
  have haK : a ∈ Grid b K := grid_mono _ (by unfold K; omega) ha
  have hcK : c ∈ Grid b K := grid_mono _ (by unfold K; omega) hc
  refine ⟨K, le_max_left _ _, ?_⟩
  rcases lt_trichotomy a c with hac|hac|hac
  · exact ⟨a,haK,c,hcK,ha₁,hac,hmid⟩
  · rw [hac, sub_self, abs_zero] at hmid
    linarith
  · exact ⟨c,hcK,a,haK,hc₁,hac,by rwa [abs_sub_comm]⟩

lemma jumps_of_oscillates {u : ℕ → ℝ} (hu : ∀ i, |u i| ≤ 1) {b : ℕ} {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hscale : 1 ≤ (b:ℝ)*ε)
    (ho : oscillates ε (mean u)) (H : ℕ) :
    ∃ J, HasJumps (fun n => n ∈ Grid b J) ε H (mean u) := by
  induction H with
  | zero => exact ⟨0, ∅, by simp⟩
  | succ H ih =>
    obtain ⟨J, S, hsize, hS, hsep⟩ := ih
    obtain ⟨K,hK,a,ha,c,hc,hbig,hac,hmid⟩ := new_pair hu hb hε hscale ho J
    have hlt (p : ℕ × ℕ) (hp : p ∈ S) : p.2 < a :=
      (grid_level (hS p hp).2.1).2.trans_le hbig
    have hn : (a,c) ∉ S := by
      intro hm
      exact hac.asymm (hlt _ hm)
    refine ⟨K, insert (a,c) S, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hn]
      omega
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl|hp
      · exact ⟨ha,hc,hac,hmid⟩
      · exact ⟨grid_mono b hK (hS p hp).1, grid_mono b hK (hS p hp).2.1, (hS p hp).2.2⟩
    · rw [Finset.coe_insert]
      exact hsep.insert fun q hq _ => ⟨Or.inr (hlt q hq), Or.inl (hlt q hq)⟩

lemma dense_residues {a lo hi W : ℕ} (ha : lo+a ≤ hi) (hb : hi ≤ W) (q : ℕ) :
    q*a ≤ ((Finset.range (W*q)).filter fun i => lo ≤ i % W ∧ i % W < hi).card := by
  let P := Finset.range q ×ˢ Finset.range a
  have hin (p : ℕ × ℕ) (hp : p ∈ P) : p.1 < q ∧ p.2 < a := by
    simpa only [P, Finset.mem_product, Finset.mem_range] using hp
  have he (p : ℕ × ℕ) (hp : p ∈ P) :
      (lo+p.2+W*p.1) % W = lo+p.2 := by
    have := (hin p hp).2
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hcard : P.card = q*a := by simp [P]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun p => lo+p.2+W*p.1) ?_ ?_
  · intro p hp
    obtain ⟨hq,hpa⟩ := hin p hp
    have hlow := Nat.mul_le_mul_left W hq
    rw [Nat.mul_succ] at hlow
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (show lo+p.2+W*p.1 < W*q by omega), ?_⟩
    rw [he p hp]
    omega
  · intro p hp z hz heq
    change lo+p.2+W*p.1=lo+z.2+W*z.1 at heq
    have he₂ : lo+p.2=lo+z.2 := by rw [← he p hp, heq, he z hz]
    have := (hin p hp).2
    rw [he₂] at heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0<W) (Nat.add_left_cancel heq))
      (Nat.add_left_cancel he₂)

lemma interior_mass (P : Profile) {b J n : ℕ} (hn : n ∈ Grid b J) :
    7 * (64 * P.M * 2^J:ℝ) ≤ 8 * ∑ i ∈ Finset.range (64 * P.M * 2^J),
      if Interior P i n then (1:ℝ) else 0 := by
  let j := Nat.log 2 n
  obtain ⟨q,hq⟩ := Nat.pow_dvd_pow 2 (grid_level hn).1
  change (2:ℕ)^J = 2^j*q at hq
  have ht := dense_residues (lo:=3*P.M*2^j) (a:=58*P.M*2^j)
    (hi:=61*P.M*2^j) (W:=64*P.M*2^j) (by exact le_of_eq (by ring))
      (by nlinarith [Nat.zero_le (P.M*2^j)]) q
  have hh : q*(58*P.M*2^j) ≤
      ((Finset.range (64*P.M*2^j*q)).filter fun i => Interior P i n).card := by
    convert ht using 2
    ext i
    exact ⟨fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h),
      fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h)⟩
  have h : 7*(64*P.M*2^J) ≤ 8*((Finset.range (64*P.M*2^J)).filter fun i => Interior P i n).card := by
    rw [hq, ← Nat.mul_assoc (64*P.M)]
    refine le_trans ?_ (Nat.mul_le_mul_left 8 hh)
    nlinarith [Nat.zero_le (q*P.M*2^j)]
  rw [Finset.sum_boole]
  exact_mod_cast h

def allowed (P : Profile) (J b i : ℕ) (ε : ℝ) (H : ℕ) (v : ℕ → ℝ) :=
  HasJumps (fun n => n ∈ Grid b J ∧ Interior P i n) ε H v

def goodAt (P : Profile) (i : ℕ) (p : ℕ × ℕ) : Prop := Interior P i p.1 ∧ Interior P i p.2

lemma goodAt_mass (P : Profile) {b J : ℕ} {p : ℕ × ℕ}
    (h₁ : p.1 ∈ Grid b J) (h₂ : p.2 ∈ Grid b J) :
    3 * (64 * P.M * 2^J:ℝ) ≤ 4 * ∑ i ∈ Finset.range (64 * P.M * 2^J),
      if goodAt P i p then (1:ℝ) else 0 := by
  have hh := Finset.sum_le_sum (s:=Finset.range (64 * P.M * 2^J)) (fun i _ =>
    show (if Interior P i p.1 then (1:ℝ) else 0) + (if Interior P i p.2 then 1 else 0) ≤
      1 + (if goodAt P i p then 1 else 0) from by
        unfold goodAt
        by_cases hp : Interior P i p.1 <;> by_cases hq : Interior P i p.2 <;> norm_num [hp,hq])
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith [interior_mass P h₁, interior_mass P h₂]

lemma incidence (P : Profile) {J b H : ℕ} {ε : ℝ} {v : ℕ → ℝ} (hH : 0 < H)
    (h : HasJumps (fun n => n ∈ Grid b J) ε (2*H) v) :
    (64 * P.M * 2^J : ℝ) ≤ 2 * ∑ i ∈ Finset.range (64 * P.M * 2^J),
      if allowed P J b i ε H v then (1:ℝ) else 0 := by
  obtain ⟨S,hsize,hS,hsep⟩ := h
  let I := Finset.range (64 * P.M * 2^J)
  let R (i : ℕ) (p : ℕ × ℕ) := if goodAt P i p then (1:ℝ) else 0
  let U (i : ℕ) := if allowed P J b i ε H v then (1:ℝ) else 0
  have low : ∑ _p ∈ S, (3 * (64 * P.M * 2^J:ℝ)) ≤ ∑ p ∈ S, 4 * ∑ i ∈ I, R i p :=
    Finset.sum_le_sum fun p hp => goodAt_mass P (hS p hp).1 (hS p hp).2.1
  have high : ∑ i ∈ I, 2 * ∑ p ∈ S, R i p ≤ ∑ i ∈ I, (S.card:ℝ)*(1+U i) := by
    apply Finset.sum_le_sum
    intro i _
    unfold R U
    rw [Finset.sum_boole]
    split
    · have ht : ((S.filter (goodAt P i)).card:ℝ) ≤ S.card := by
        exact_mod_cast Finset.card_filter_le S (goodAt P i)
      linarith
    · rename_i hn
      have ht : (S.filter (goodAt P i)).card < H := by
        by_contra! hm
        apply hn
        refine ⟨S.filter (goodAt P i), hm, ?_, hsep.mono (Finset.filter_subset _ _)⟩
        intro p hp
        have ⟨hp₁,hp₂⟩ := Finset.mem_filter.mp hp
        exact ⟨⟨(hS p hp₁).1,hp₂.1⟩,⟨(hS p hp₁).2.1,hp₂.2⟩,(hS p hp₁).2.2⟩
      rw [add_zero, mul_one]
      exact_mod_cast (by omega : 2*(S.filter (goodAt P i)).card ≤ S.card)
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm] at low
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one] at high
  have hi : (I.card:ℝ) = 64 * P.M * 2^J := by simp [I]
  rw [hi] at high
  have hpos : 0 < (S.card:ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  change (64 * P.M * 2^J:ℝ) ≤ 2 * ∑ i ∈ I, U i
  apply (mul_le_mul_iff_right₀ hpos).mp
  linarith

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X}

lemma jumps_meas (D : ℕ → Prop) (ε : ℝ) (H : ℕ) {v : X → ℕ → ℝ}
    (hv : ∀ n, Measurable fun x => v x n) :
    MeasurableSet {x | HasJumps D ε H (v x)} := by
  unfold HasJumps
  apply Measurable.setOf
  apply Measurable.exists
  intro S
  refine measurable_const.and (Measurable.and ?_ measurable_const)
  apply Measurable.forall
  intro p
  refine measurable_const.imp (measurable_const.and
    (measurable_const.and (measurable_const.and ?_)))
  exact measurableSet_setOfPred.mp (measurableSet_lt measurable_const
    (((hv p.1).sub (hv p.2)).abs))

def verifyAt (P : Profile) (b J H : ℕ) (ε : ℝ) (v : X → ℕ → ℝ) (i : ℕ) : Set X :=
  {x | allowed P J b i ε H (v x)}

def fullAt (b J H : ℕ) (ε : ℝ) (v : X → ℕ → ℝ) : Set X :=
  {x | HasJumps (fun n => n ∈ Grid b J) ε (2*H) (v x)}

lemma count_integral (I : Finset ℕ) (S : ℕ → Set X) (hS : ∀ i, MeasurableSet (S i)) :
    Integrable (fun x => ∑ i ∈ I, if x ∈ S i then (1:ℝ) else 0) μ ∧
    (∫ x, ∑ i ∈ I, if x ∈ S i then (1:ℝ) else 0 ∂μ) = ∑ i ∈ I, μ.real (S i) := by
  let U (i : ℕ) := (S i).indicator (1 : X → ℝ)
  have hi (i : ℕ) (_ : i ∈ I) : Integrable (U i) μ :=
    (integrable_const (1:ℝ)).indicator (hS i)
  change Integrable (fun x => ∑ i ∈ I, U i x) μ ∧
    (∫ x, ∑ i ∈ I, U i x ∂μ) = ∑ i ∈ I, μ.real (S i)
  refine ⟨integrable_finsetSum I hi, ?_⟩
  rw [integral_finsetSum I hi]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_one (hS i)

lemma transfer_measure (P : Profile) (hT : MeasurePreserving T μ μ) (b J H : ℕ) (ε η : ℝ)
    (hH : 0 < H) {v : X → ℕ → ℝ} (hv : ∀ n, Measurable fun x => v x n)
    (hcount : ∀ x, (∑ i ∈ Finset.range (64 * P.M * 2^J),
      if allowed P J b i ε H (v (T^[i] x)) then (1:ℝ) else 0) ≤ η*(64 * P.M * 2^J)) :
    μ.real (fullAt b J H ε v) ≤ 2 * η := by
  let I := Finset.range (64 * P.M * 2^J)
  let B : ℝ := 64 * P.M * 2^J
  let E := fullAt b J H ε v
  let S := verifyAt P b J H ε v
  let S' (i : ℕ) := (T^[i]) ⁻¹' S i
  have hm : MeasurableSet E := jumps_meas _ _ _ hv
  have hs (i : ℕ) : MeasurableSet (S i) := jumps_meas _ _ _ hv
  have hs' (i : ℕ) : MeasurableSet (S' i) :=
    (hs i).preimage (hT.iterate i).measurable
  obtain ⟨hS,hint⟩ := count_integral (μ:=μ) I S hs
  obtain ⟨hS',hint'⟩ := count_integral (μ:=μ) I S' hs'
  have h₁ : B * μ.real E ≤ 2 * ∑ i ∈ I, μ.real (S i) := by
    rw [← hint, ← integral_indicator_one hm, ← integral_const_mul, ← integral_const_mul]
    apply integral_mono (((integrable_const (1:ℝ)).indicator hm).const_mul B) (hS.const_mul 2)
    intro x
    dsimp only
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, mul_one]
      exact incidence P hH hx
    · rw [Set.indicator_of_notMem hx, mul_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by split <;> norm_num)
  have h₂ : ∑ i ∈ I, μ.real (S i) ≤ η*B := by
    have he (i : ℕ) : μ.real (S' i) = μ.real (S i) :=
      (hT.iterate i).measureReal_preimage (hs i).nullMeasurableSet
    simp_rw [he] at hint'
    rw [← hint']
    simpa using integral_mono hS' (integrable_const (η*B)) hcount
  have hmpos : 0 < P.M := P.hM
  have hpos : 0 < B := by unfold B; positivity
  apply (mul_le_mul_iff_right₀ hpos).mp
  change B * μ.real E ≤ B * (2*η)
  linarith

def UnitReal (f : X → ℝ) : Prop := Measurable f ∧ ∀ x, |f x| ≤ 1

abbrev act (τ : X ≃ᵐ X) (z : ℤ) := (τ.toEquiv : Equiv.Perm X)^z

variable {τ : X ≃ᵐ X}

omit [IsProbabilityMeasure μ] in
lemma act_preserving (hτ : MeasurePreserving τ μ μ) (z : ℤ) :
    MeasurePreserving (act τ z) μ μ := by
  unfold act
  cases z with
  | ofNat n =>
    change MeasurePreserving (⇑((τ.toEquiv : Equiv.Perm X) ^ (n:ℤ))) μ μ
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact hτ.iterate n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    exact (MeasurePreserving.symm τ hτ).iterate (n+1)

def productR {d : ℕ} (a : Fin d → ℤ) (τ : X ≃ᵐ X) (f : Fin d → X → ℝ)
    (x : X) (n : ℕ) : ℝ := ∏ j, f j (act τ (a j * (n:ℤ)) x)

def orbit (P : Profile) (τ : X ≃ᵐ X) (f : Fin P.k → X → ℝ) (x : X) : Tuple P :=
  fun j z => f j (act τ z x)

lemma orbit_id (P : Profile) (τ : X ≃ᵐ X) (f : Fin P.k → X → ℝ) (x : X) (i : ℕ) :
    avg P (orbit P τ f x) i = mean (productR P.a τ f ((⇑τ)^[i] x)) := by
  funext N
  unfold avg mean
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  unfold orbit productR act
  apply Finset.prod_congr rfl
  intro j _
  rw [add_comm (i:ℤ), zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow]
  rfl

lemma real_horizon {P : Profile} (hp : FiniteJump P) (hτ : MeasurePreserving τ μ μ)
    {f : Fin P.k → X → ℝ} (hf : ∀ i, UnitReal (f i)) {ε η : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 < η) (hη₁ : η ≤ 1) :
    μ.real {x | oscillates ε (mean (productR P.a τ f x))} ≤ 2*η := by
  obtain ⟨b,H,hb,hscale,hH,hjump⟩ := hp ε η hε hε₁ hη hη₁
  let v (x : X) := mean (productR P.a τ f x)
  have hv (N : ℕ) : Measurable fun x => v x N := by
    refine (measurable_const (a:=((N:ℝ)⁻¹))).mul (Finset.measurable_fun_sum
      (f:=fun i x => productR P.a τ f x i) (Finset.Icc 1 N) ?_)
    intro n _
    exact Finset.measurable_fun_prod (f:=fun j x => f j (act τ (P.a j * (n:ℤ)) x))
      Finset.univ fun j _ => (hf j).1.comp (act_preserving hτ _).measurable
  let E (J : ℕ) := fullAt b J H ε v
  have hE : Monotone E := by
    intro J K hJK x hx
    obtain ⟨S,hs,hS,hsep⟩ := hx
    refine ⟨S,hs,?_,hsep⟩
    exact fun p hp => ⟨grid_mono _ hJK (hS p hp).1, grid_mono _ hJK (hS p hp).2.1,
      (hS p hp).2.2⟩
  have he (J : ℕ) : μ.real (E J) ≤ 2*η := by
    apply transfer_measure P hτ b J H ε η hH hv
    intro x
    have ho : Bounded P (orbit P τ f x) := fun i _ => (hf i).2 _
    have hu := hjump J _ ho
    rw [Finset.natCast_card_filter] at hu
    simp_rw [orbit_id] at hu
    exact hu
  have hs : {x | oscillates ε (mean (productR P.a τ f x))} ⊆ ⋃ J, E J := by
    intro x hx
    have hu (i : ℕ) : |productR P.a τ f x i| ≤ 1 := by
      rw [productR, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => (hf j).2 _)
    exact Set.mem_iUnion.mpr (jumps_of_oscillates hu hb hε hscale hx (2*H))
  rw [measureReal_def, ← ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)]
  refine (measure_mono hs).trans ?_
  rw [hE.measure_iUnion]
  exact iSup_le fun J => (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)).mpr (he J)

lemma real_limit {P : Profile} (hp : FiniteJump P) (hτ : MeasurePreserving τ μ μ)
    {f : Fin P.k → X → ℝ} (hf : ∀ i, UnitReal (f i)) :
    ∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (mean (productR P.a τ f x)) atTop (nhds l) := by
  let ε (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have he₁ (n : ℕ) : ε n ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hall : ∀ᵐ x ∂μ, ∀ n, ¬ oscillates (ε n) (mean (productR P.a τ f x)) := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    simp only [not_not]
    apply (measureReal_eq_zero_iff (by finiteness)).mp
    let m := μ.real {x | oscillates (ε n) (mean (productR P.a τ f x))}
    have hm : 0 ≤ m := measureReal_nonneg
    by_contra hn
    have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm hn)
    have hb := real_horizon hp hτ hf (he n) (he₁ n)
      (show 0 < min (m/4) 1 by positivity) (min_le_right _ _)
    change m ≤ _ at hb
    linarith [min_le_left (m/4) (1:ℝ)]
  filter_upwards [hall] with x hx
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro δ hδ
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < δ/5 by positivity)
  change ε n < δ / 5 at hn
  specialize hx n
  unfold oscillates at hx
  push Not at hx
  obtain ⟨N,hN⟩ := hx
  refine ⟨N, fun m hm k hk => ?_⟩
  rw [Real.dist_eq]
  linarith [hN m hm k hk]

variable {d : ℕ}

def together (a : Fin d → ℤ) (f : Fin d → X → ℝ) (t : ℤ) (x : X) : ℝ :=
  ∏ j ∈ Finset.univ with a j = t, f j x

lemma together_unit (a : Fin d → ℤ) {f : Fin d → X → ℝ} (hf : ∀ j, UnitReal (f j))
    (t : ℤ) : UnitReal (together a f t) := by
  refine ⟨Finset.measurable_fun_prod _ (fun j _ => (hf j).1), ?_⟩
  intro x
  rw [together, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => (hf j).2 _)

lemma group_id (a : Fin d → ℤ) (τ : X ≃ᵐ X) (f : Fin d → X → ℝ) (S : Finset ℤ)
    (hz : 0 ∉ S) (hs : ∀ j, a j ∈ insert 0 S) (x : X) (n : ℕ) :
    productR a τ f x n = together a f 0 x *
      ∏ t ∈ S, together a f t (act τ (t*n) x) := by
  unfold productR
  have he : ∀ j ∈ Finset.univ, a j ∈ insert 0 S := fun j _ => hs j
  rw [← Finset.prod_fiberwise_of_maps_to he, Finset.prod_insert hz]
  congr 1
  · unfold together
    apply Finset.prod_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2, zero_mul, act, zpow_zero, Equiv.Perm.one_apply]
  · apply Finset.prod_congr rfl
    intro t _
    unfold together
    apply Finset.prod_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]

lemma real_all (hp : ∀ P, FiniteJump P) (hτ : MeasurePreserving τ μ μ)
    (a : Fin d → ℤ) {f : Fin d → X → ℝ} (hf : ∀ j, UnitReal (f j)) :
    ∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (mean (productR a τ f x)) atTop (nhds l) := by
  let S : Finset ℤ := insert (-1) (insert 1 ((Finset.univ.image a).erase 0))
  have hz : 0 ∉ S := by simp [S]
  have hs (j : Fin d) : a j ∈ insert 0 S := by
    by_cases h : a j = 0
    · simp [h]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem a (Finset.mem_univ j)⟩)))
  have hk : 2 ≤ S.card := by
    rw [← Finset.card_pair (a:=(-1:ℤ)) (b:=1) (by decide)]
    exact Finset.card_le_card (by simp [S])
  let e := S.equivFin.symm
  let P : Profile := {
    k := S.card
    M := 1 + S.sup Int.natAbs
    a := fun j => (e j).val
    hk := hk
    hM := Nat.le_add_right _ _
    nz := fun j hj => hz (hj ▸ (e j).property)
    inj := fun _ _ h => e.injective (Subtype.ext h)
    le := fun j => (Finset.le_sup (f:=Int.natAbs) (e j).property).trans (Nat.le_add_left _ _)
  }
  let F : Fin P.k → X → ℝ := fun j => together a f (P.a j)
  have hu (j : Fin P.k) : UnitReal (F j) := together_unit a hf _
  have hprod (x : X) (n : ℕ) : productR a τ f x n = together a f 0 x * productR P.a τ F x n := by
    rw [group_id a τ f S hz hs]
    congr 1
    have hi := e.prod_comp (fun z : S => together a f z.val (act τ (z.val*n) x))
    rw [← Finset.prod_coe_sort]
    exact hi.symm
  filter_upwards [real_limit (hp P) hτ hu] with x hx
  obtain ⟨l,hl⟩ := hx
  refine ⟨together a f 0 x * l, (hl.const_mul _).congr' ?_⟩
  apply Eventually.of_forall
  intro N
  dsimp only [mean]
  simp_rw [hprod x, ← Finset.mul_sum]
  ring

def point (μ : Measure X) (F : X → ℕ → ℂ) : Prop :=
  ∀ᵐ x ∂μ, ∃ L : ℂ, Tendsto (fun N : ℕ =>
    (N:ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F x n) atTop (nhds L)

omit [IsProbabilityMeasure μ] in
lemma normalized {φ : X → ℂ} (hφ : MemLp φ ⊤ μ) :
    ∃ (c : ℂ) (a d : X → ℝ), UnitReal a ∧ UnitReal d ∧
      ∀ᵐ x ∂μ, φ x = c * ((a x : ℂ) + (d x : ℂ)*Complex.I) := by
  let y := hφ.aemeasurable.mk φ
  have hy : Measurable y := hφ.aemeasurable.measurable_mk
  let R := max 1 (lpNorm φ ⊤ μ)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  let z := fun x => if ‖y x‖ ≤ R then y x / (R:ℂ) else 0
  have hz : Measurable z :=
    (hy.div_const (R:ℂ)).ite (measurableSet_le hy.norm measurable_const) measurable_const
  have hz₁ (x : X) : ‖z x‖ ≤ 1 := by
    unfold z
    split
    · rename_i h
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_le_iff₀ hR, one_mul]
      exact h
    · simp
  refine ⟨R, fun x => (z x).re, fun x => (z x).im,
    ⟨hz.re, fun x => (Complex.abs_re_le_norm _).trans (hz₁ x)⟩,
    ⟨hz.im, fun x => (Complex.abs_im_le_norm _).trans (hz₁ x)⟩, ?_⟩
  filter_upwards [hφ.aemeasurable.ae_eq_mk, ae_le_lpNorm_exponent_top hφ] with x hx hnorm
  change φ x = y x at hx
  have hb : ‖y x‖ ≤ R := by rw [← hx]; exact hnorm.trans (le_max_right _ _)
  rw [Complex.re_add_im, show z x = y x / R from ite_eq_left hb,
    mul_div_cancel₀ _ (by exact_mod_cast hR.ne' : (R:ℂ) ≠ 0)]
  exact hx

omit [IsProbabilityMeasure μ] in
lemma slot (hτ : MeasurePreserving τ μ μ) (r : ℤ) (W : X → ℕ → ℂ)
    (hw : ∀ a, UnitReal a → point μ (fun x n => W x n * (a (act τ (r*(n:ℤ)) x):ℂ)))
    {φ : X → ℂ} (hφ : MemLp φ ⊤ μ) :
    point μ (fun x n => W x n * φ (act τ (r*(n:ℤ)) x)) := by
  obtain ⟨c,a,d,ha,hd,he⟩ := normalized hφ
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, φ (act τ (r*(n:ℤ)) x) =
      c * ((a (act τ (r*(n:ℤ)) x):ℂ) + (d (act τ (r*(n:ℤ)) x):ℂ)*Complex.I) :=
    ae_all_iff.mpr fun n => (act_preserving hτ (r*(n:ℤ))).quasiMeasurePreserving.ae he
  filter_upwards [hall, hw a ha, hw d hd] with x hx h₁ h₂
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  refine ⟨c*(u + v*Complex.I), ?_⟩
  apply ((hu.add (hv.mul_const Complex.I)).const_mul c).congr'
  apply Eventually.of_forall
  intro N
  dsimp only
  simp_rw [hx]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  ring

lemma real_point (hp : ∀ P, FiniteJump P) (hτ : MeasurePreserving τ μ μ)
    (a : Fin d → ℤ) {f : Fin d → X → ℝ} (hf : ∀ i, UnitReal (f i)) :
    point μ (fun x n => ∏ j, (f j (act τ (a j * (n:ℤ)) x) : ℂ)) := by
  filter_upwards [real_all hp hτ a hf] with x hx
  obtain ⟨l,hl⟩ := hx
  refine ⟨l, ?_⟩
  simpa only [Function.comp_def, mean, productR, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_prod] using
    (Complex.continuous_ofReal.tendsto l).comp hl

def mixFactor (τ : X ≃ᵐ X) (a : Fin d → ℤ) (f : Fin d → X → ℂ)
    (I : Finset (Fin d)) (r : Fin d → X → ℝ) (x : X) (n : ℕ) (i : Fin d) : ℂ :=
  if i ∈ I then f i (act τ (a i * (n:ℤ)) x) else r i (act τ (a i * (n:ℤ)) x)

lemma mix_point (hp : ∀ P, FiniteJump P) (hτ : MeasurePreserving τ μ μ)
    (a : Fin d → ℤ) (f : Fin d → X → ℂ) (hf : ∀ i, MemLp (f i) ⊤ μ)
    (I : Finset (Fin d)) :
    ∀ r : Fin d → X → ℝ, (∀ i, UnitReal (r i)) →
      point μ (fun x n => ∏ j, mixFactor τ a f I r x n j) := by
  induction I using Finset.induction_on with
  | empty =>
    intro r hr
    simpa [mixFactor] using real_point hp hτ a hr
  | @insert i I hi ih =>
    intro r hr
    let W (x : X) (n : ℕ) := ∏ j ∈ Finset.univ.erase i, mixFactor τ a f I r x n j
    have hw : ∀ u, UnitReal u → point μ (fun x n => W x n * (u (act τ (a i * (n:ℤ)) x):ℂ)) := by
      intro u hu
      let R := Function.update r i u
      have hR (j : Fin d) : UnitReal (R j) := by
        by_cases hji : j=i
        · simpa [R,hji] using hu
        · simpa [R,hji] using hr j
      have he (x : X) (n : ℕ) :
          (∏ j, mixFactor τ a f I R x n j) = W x n * (u (act τ (a i * (n:ℤ)) x):ℂ) := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
        congr 1
        · apply Finset.prod_congr rfl
          intro j hj
          simp [mixFactor,R,(Finset.mem_erase.mp hj).1]
        · simp [mixFactor,R,hi]
      simp_rw [← he]
      exact ih R hR
    have he (x : X) (n : ℕ) :
        (∏ j, mixFactor τ a f (insert i I) r x n j) = W x n * f i (act τ (a i * (n:ℤ)) x) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      congr 1
      · apply Finset.prod_congr rfl
        intro j hj
        simp [mixFactor,(Finset.mem_erase.mp hj).1]
      · simp [mixFactor]
    simp_rw [he]
    exact slot hτ (a i) W hw (hf i)

end TransferCore

open TransferCore

theorem pointwise_of_finite_jump (h : ∀ p : Profile, FiniteJump p) : (∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasureTheory.MeasurePreserving T μ μ → ∀ d : ℕ, ∀ a : Fin d → ℤ, ∀ f : Fin d → X → ℂ, (∀ j, MeasureTheory.MemLp (f j) ⊤ μ) → ∀ᵐ x ∂μ, ∃ L : ℂ, Filter.Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ j, f j (((T.toEquiv : Equiv.Perm X) ^ (a j * (n : ℤ))) x)) Filter.atTop (nhds L)) := by
  intro X _ μ _ τ hτ d a f hf
  have hz : ∀ _i : Fin d, UnitReal (fun _ : X => 0) := fun _ =>
    ⟨measurable_const, fun _ => by simp⟩
  have he := mix_point h hτ a f hf Finset.univ (fun _ _ => 0) hz
  simpa only [point,mixFactor,Finset.mem_univ,ite_true,act] using he

end

end Multi
