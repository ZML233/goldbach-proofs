import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Columns

/- Squarefree rows, logarithmic sizes and the two sieve bounds. -/

noncomputable section
open scoped BigOperators Classical
open Finset Filter
open Conjectures.QuadraticPrimes.LpfBaselineAux
open Conjectures.QuadraticPrimes.LpfBaselineRootPhases
open Conjectures.QuadraticPrimes.LpfBaselineDensity
open Conjectures.QuadraticPrimes.RedAForcedClass
open Conjectures.QuadraticPrimes.RedAForcedSieve
open Conjectures.QuadraticPrimes.RedASquarefreeMod
open Conjectures.QuadraticPrimes.RedASquarefreeSieve
open Conjectures.QuadraticPrimes.RedASquarefreeChebyshev

namespace Conjectures.QuadraticPrimes.MarkedCofactor

namespace Profile

namespace Columns

open MeasureTheory

abbrev Price := (ℕ → ℝ) → Parts → ℝ

def balance (x : ℕ → ℝ) (M : ℝ) (G : Price) (T : Parts) :=
  (M - ∑ p ∈ T, x p) * G x T - ∑ p ∈ T, G x (T.erase p)

/-- Only the part at or below the distribution level needs a computed integral. -/
structure Extension (N K ε : ℝ) (R : Program) (G : Price) : Prop where
  lower : 7/4 < N
  upper : N < 9/5
  room : 0 < ε
  profit : 0 < gain R
  shortEval : ∀ (x : ℕ → ℝ) (T : Parts), (∀ p ∈ T, 0 ≤ x p) →
    (∑ p ∈ T, x p) ≤ level → G x T = eval x R T
  outside : ∀ (x : ℕ → ℝ) (T : Parts), (∀ p ∈ T, 0 ≤ x p ∧ x p ≤ K) →
    level < ∑ p ∈ T, x p → (∑ p ∈ T, x p) ≤ N →
    0 ≤ balance x N G T ∧ 0 ≤ balance x (N-ε) G T

variable {R : Program} {N K ε : ℝ} {G : Price}

lemma Extension.short_eq (h : Extension N K ε R G) {X : ℕ} {T : Parts}
    (hT : size X T ≤ level) : G (score X) T = eval (score X) R T :=
  h.shortEval _ _ (fun p _ => score_nn X p) hT

lemma Extension.adjusted_eq (h : Extension N K ε R G) {X : ℕ} {T : Parts}
    (M κ : ℝ) (hT : size X T ≤ level) :
    adjustedRow X M κ (G (score X)) T = adjustedRow X M κ (fit X R 0) T := by
  have hs : (∑ p ∈ T, G (score X) (T.erase p)) =
      ∑ p ∈ T, eval (score X) R (T.erase p) := by
    refine sum_congr rfl fun p _ => h.short_eq ?_
    exact (size_le (erase_subset p T)).trans hT
  simp only [adjustedRow, row, h.short_eq hT, hs, fit, zero_mul, sub_zero]

lemma Extension.stable (h : Extension N K ε R G) {M : ℝ} (hl : N-ε ≤ M) (hu : M ≤ N)
    (X : ℕ) (T : Parts) (ht : level < size X T) (hs : size X T ≤ M)
    (hsmall : ∀ p ∈ T, score X p ≤ K) : 0 ≤ row X M (G (score X)) T := by
  obtain ⟨h1,h2⟩ := h.outside (score X) T (fun p hp => ⟨score_nn X p,hsmall p hp⟩)
    ht (hs.trans hu)
  change 0 ≤ balance (score X) M G T
  unfold balance at h1 h2 ⊢
  rcases le_total 0 (G (score X) T) with hpos|hneg
  · linarith only [h2,mul_le_mul_of_nonneg_right hl hpos]
  linarith only [h1,mul_le_mul_of_nonpos_right hu hneg]

lemma Extension.good (h : Extension N K ε R G) {κ : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1)
    (hl : 7/4 ≤ N-κ) (he : 2*κ ≤ ε) (z : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ g, Good z X (N-κ) κ (envelope R) (gain R/2) K g := by
  have hlim := (eval_average z R).eventually
    (lt_mem_nhds (show gain R/2 < gain R by linarith only [h.profit]))
  filter_upwards [hlim] with X hm
  refine ⟨G (score X),?_,?_,?_,?_⟩
  · intro T ht
    have hs := (short_mem.mp ht).2
    rw [h.short_eq hs]
    have hf := fit_bound R (le_refl 0) hs
    simp only [fit,zero_mul,sub_zero,add_zero] at hf
    have hw := weight_pos R
    unfold envelope
    linarith only [hw,hf,show 0 ≤ (width R:ℝ)*weight R by positivity]
  · intro T ht
    have hs := (short_mem.mp ht).2
    rw [h.adjusted_eq _ _ hs]
    exact fit_cost R hl ((sub_le_self _ hk).trans_lt h.upper) hk hk' le_rfl zero_le_one hs
  · have hi : model z X (G (score X)) = model z X (eval (score X) R) := by
      exact sum_congr rfl fun T ht => congrArg (_ * ·) (h.short_eq (short_mem.mp ht).2)
    rw [hi]
    exact le_of_lt hm
  intro M hM T _
  obtain ⟨ha,hb⟩ := abs_le.mp hM
  exact h.stable (by linarith only [hb,he]) (by linarith only [ha]) X T

end Columns

end Profile

namespace Profile

theorem density_inside {N κ B δ K : ℝ} (hb : 0 < B) (hδ : 0 < δ)
    (hN : 7/4 < N) (hN' : N < 9/5) (hk : 0 < κ)
    (hκ : κ * (Real.exp 4 * B) ≤ δ * (N - level) / 4)
    (h : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ g, Good z X N κ B δ K g) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let a := max (2 - N - κ/2) ((2-N+1/5)/2)
  have ha : 1/5 < a := lt_max_of_lt_right (by linarith only [hN'])
  let A : Strip := ⟨a, 2-N,ha,max_lt (by linarith only [hk]) (by linarith only [hN']),
    by linarith only [hN]⟩
  have hN0 : level < N := by unfold level; linarith only [hN]
  have h1 : N - κ/2 ≤ 2 - A.b := by change _ ≤ 2 - (2-N); linarith only [hk]
  have h2 : 2 - A.a ≤ N + κ/2 := by
    change 2 - a ≤ _
    linarith only [show 2-N-κ/2 ≤ a from le_max_left _ _]
  have hl := sub_pos.mpr hN0
  have hp : 0 < bound B := mul_pos (Real.exp_pos 4) hb
  have he := (by positivity : 0 < δ * (N - level) / 2 / bound B)
  have hi := A.positive_density he (certificate A hb hδ hN0 hk hκ h1 h2 h)
  exact ⟨A,by change 2-N < 1/4; linarith only [hN],_,div_pos (mul_pos he A.limit_pos) (by norm_num),hi⟩

namespace Columns

variable {R : Program} {N K : ℝ}

theorem Test.density_inside (h : Test N K R) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop,
      e * X ≤ ((A.candidates K X).card : ℝ) := by
  let u := min 1 (gain R/4 / Real.exp 4)
  have hw := weight_pos R
  have hp := h.profit
  have hb := envelope_pos R
  have hu : 0 < u := by unfold u; positivity
  have hfit : u * Real.exp 4 ≤ gain R / 4 :=
    (le_div_iff₀ (Real.exp_pos 4)).mp (min_le_right _ _)
  let κ := min (min 1 ((N-7/4)/2)) (min (u/(16*weight R)) ((gain R / 4 / 8) /
    (Real.exp 4 * envelope R)))
  have hN : 0 < N-7/4 := sub_pos.mpr h.lower
  have hk : 0 < κ := by unfold κ; positivity
  have hk1 : κ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hkN : κ ≤ (N-7/4)/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hl : 7/4 < N-κ := by linarith only [hkN,hN]
  have hk2 : κ ≤ u/(16*weight R) := (min_le_right _ _).trans (min_le_left _ _)
  have hku : 16*κ*weight R ≤ u := by
    rw [mul_comm 16, mul_assoc]
    exact (le_div_iff₀ (by positivity : 0 < 16*weight R)).mp hk2
  have hk3 : κ ≤ (gain R / 4 / 8) / (Real.exp 4 * envelope R) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hcost : κ * (Real.exp 4 * envelope R) ≤ gain R / 4 * (N-κ-level) / 4 := by
    refine ((le_div_iff₀ (by positivity : 0 < Real.exp 4 * envelope R)).mp hk3).trans ?_
    have hv : 1/2 ≤ N-κ-level := by unfold level; linarith only [hl]
    linarith only [mul_le_mul_of_nonneg_left hv hp.le]
  exact Profile.density_inside hb (by positivity : 0 < gain R / 4) hl
    ((sub_le_self N hk.le).trans_lt h.upper) hk hcost
    (h.good hu.le (min_le_left _ _) hfit hk.le hk1 hl.le hku)

end Columns

end Profile

namespace Profile.Columns.Boxes

lemma eval_join (x : ℕ → ℝ) (R S : Program) (T : Parts) :
    eval x (R ++ S) T = eval x R T + eval x S T := by
  induction R with
  | nil => simp [eval]
  | cons h R ih =>
    rcases h with ⟨a,L⟩
    simp only [List.cons_append,eval,ih,add_assoc]

end Profile.Columns.Boxes

namespace Shared

def block (X q : ℕ) := (Ioc X (2*X)).filter fun n =>
  Even n ∧ Squarefree (n^2+1) ∧ q ∣ n^2+1
def strong (K : ℝ) (X q : ℕ) := (block X q).filter fun n => ¬SmallFactors X n K

lemma total_upper (A : Strip) {X : ℕ} (hx : 5 ≤ X) :
    (∑ q ∈ A.set X, ((block X q).card : ℝ)) ≤ 15 * X := by
  calc
    _ ≤ ∑ q ∈ A.set X, ∑ n ∈ Ioc X (2*X), divides q n := by
      refine sum_le_sum fun q _ => ?_
      have h : block X q ⊆ (Ioc X (2*X)).filter (fun n => q ∣ n^2+1) :=
        fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.2.2⟩
      simp only [divides,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_le_card h
    _ ≤ ∑ _n ∈ Ioc X (2*X), (15:ℝ) := by
      rw [sum_comm]
      exact sum_le_sum fun n hn => A.count_markers hx (mem_Ioc.mp hn).2
    _ = _ := by rw [sum_const,Nat.card_Ioc,show 2*X-X = X by omega,nsmul_eq_mul,mul_comm]

lemma total_lower (A : Strip) (X : ℕ) (K : ℝ) :
    ((A.candidates K X).card:ℝ) ≤ ∑ q ∈ A.set X, ((strong K X q).card:ℝ) := by
  have hs : A.candidates K X ⊆ (A.set X).biUnion (strong K X) := by
    intro n hn
    obtain ⟨hi,he,hf,hl,q,hq,hd⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,he,hf,hd⟩,hl⟩⟩
  exact_mod_cast (card_le_card hs).trans (card_biUnion_le)

lemma size_upper (A : Strip) (X : ℕ) : ((A.set X).card:ℝ) ≤ (X:ℝ)^A.b := by
  have hs : A.set X ⊆ Ioc 0 ⌊(X:ℝ)^A.b⌋₊ := by
    intro p hp
    exact mem_Ioc.mpr ⟨(mem_primes hp).1.pos,(mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  have h := card_le_card hs
  rw [Nat.card_Ioc,tsub_zero] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

theorem pick (A : Strip) {e K : ℝ} {X : ℕ} (hx : 5 ≤ X) (he : 0 < e)
    (hh : e*X ≤ ((A.candidates K X).card:ℝ)) :
    ∃ q ∈ A.set X, e/60 * ((block X q).card:ℝ) +
      e/2 * (X:ℝ)^(1-A.b) ≤ ((strong K X q).card:ℝ) := by
  have h0 : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  by_contra! h
  have hu := sum_le_sum (s := A.set X) fun q hq => (h q hq).le
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hu
  have h1 := mul_le_mul_of_nonneg_left (total_upper A hx) (by positivity : 0 ≤ e/60)
  have h2 := mul_le_mul_of_nonneg_right (size_upper A X)
    (show 0 ≤ e/2 * (X:ℝ)^(1-A.b) by positivity)
  rw [mul_left_comm ((X:ℝ)^A.b), ← Real.rpow_add h0,
    show A.b + (1-A.b) = 1 by ring,Real.rpow_one] at h2
  linarith only [h1,h2,hu,total_lower A X K,hh,mul_pos he h0]

lemma volume (A : Strip) (ha : A.b < 1/4) {e : ℝ} (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^(3/4:ℝ) * Real.log X ≤ e/2 * (X:ℝ)^(1-A.b) := by
  have h := (isLittleO_log_rpow_atTop (sub_pos.mpr ha)).bound (half_pos he)
  filter_upwards [eventually_gt_atTop (1:ℕ), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h]
    with X hx hh
  have h0 : (0:ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at hh
  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ (X:ℝ)^(3/4:ℝ) by positivity)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add h0,show 3/4+(1/4-A.b) = 1-A.b by ring]

lemma marker_lt (A : Strip) (ha : A.b < 1/4) {X q : ℕ} (hx : 1 < X) (hq : q ∈ A.set X) :
    q ^ 4 < X := by
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have he := (mem_primes hq).2.2.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hx' ha)
  have h := pow_lt_pow_left₀ he (Nat.cast_nonneg _) (by decide : 4 ≠ 0)
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ X)] at h
  norm_num at h
  exact_mod_cast h

def logSmall (i j n : ℕ) :=
  Finset.sum ((n^2+1).primeFactors.filter (fun p => p^j ≤ n^i)) (fun p : ℕ => Real.log p)

lemma total_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ n ≤ 2*X, Real.log ((n^2+1 : ℕ):ℝ) ≤ (2+δ) * Real.log X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually_ge_atTop (Real.log 5 / δ)]
    with X hx hh
  intro n hn
  have h : n^2+1 ≤ 5*X^2 := by nlinarith only [Nat.pow_le_pow_left hn 2,one_le_pow₀ hx (n := 2)]
  have hx0 : (0:ℝ) < X := by exact_mod_cast hx
  refine (Real.log_le_log (by positivity) (Nat.cast_le.mpr h)).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  change Real.log 5 / δ ≤ Real.log X at hh
  push_cast
  linarith only [(div_le_iff₀ hδ).mp hh]

lemma drop {i j n p X : ℕ} (hp : p ∈ (n^2+1).primeFactors)
    (hX : 0 < X) (hpx : X ≤ p) (hle : n^i < p^j) :
    logSmall i j n + Real.log X ≤ Real.log ((n^2+1 : ℕ):ℝ) := by
  have hsub : ((n^2+1).primeFactors.filter (fun p => p^j ≤ n^i)) ⊆
      (n^2+1).primeFactors.erase p := by
    intro q hq
    obtain ⟨h,hq⟩ := mem_filter.mp hq
    exact mem_erase.mpr ⟨fun he => hle.not_ge (he ▸ hq),h⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p:ℝ)) hsub
    (fun p _ _ => Real.log_natCast_nonneg p)
  unfold logSmall
  refine (add_le_add h (Real.log_le_log (by exact_mod_cast hX : (0:ℝ) < X)
    (Nat.cast_le.mpr hpx))).trans ?_
  rw [sum_erase_add _ _ hp]
  exact log_sum_le _

lemma estimate {K δ : ℝ} {i j : ℕ} (hk : 1 < K) (hj : 0 < j)
    (hi : (i:ℝ) < K*j) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ,
      2*δ * ((block X q).card:ℝ) ≤ ((strong K X q).card:ℝ) →
      (∑ n ∈ block X q, logSmall i j n) ≤
        (2-δ) * ((block X q).card:ℝ) * Real.log X := by
  filter_upwards [eventually_gt_atTop (1:ℕ),Strip.eventual_transfer hj hi,total_log hδ]
    with X hx ht hl
  intro q hc
  have h0 : 0 < X := by omega
  have hs : (∑ n ∈ block X q, (logSmall i j n +
        (if ¬SmallFactors X n K then Real.log X else 0))) ≤
      ∑ _n ∈ block X q, (2+δ)*Real.log X := by
    refine sum_le_sum fun n hn => ?_
    have hn' := (mem_Ioc.mp (mem_filter.mp hn).1).2
    refine le_trans ?_ (hl n hn')
    split
    next h =>
      unfold SmallFactors at h
      push Not at h
      obtain ⟨p,hp,hpx⟩ := h
      have h1 : (X:ℝ) ≤ (p:ℝ) := by
        simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast hx.le : (1:ℝ) ≤ X) hk.le).trans hpx.le
      exact drop hp h0 (by exact_mod_cast h1) (ht n p hn' hpx)
    rw [add_zero]
    unfold logSmall
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => Real.log_natCast_nonneg p)).trans (log_sum_le _)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hs
  unfold strong at hc
  linarith only [hs,mul_le_mul_of_nonneg_right hc (Real.log_natCast_nonneg X)]

theorem shared (A : Strip) (ha : A.b < 1/4) {K e : ℝ} {i j : ℕ} (hk : 1 < K)
    (hj : 0 < j) (hi : (i:ℝ) < K*j) (he : 0 < e)
    (hh : ∀ᶠ X : ℕ in atTop, e*X ≤ ((A.candidates K X).card:ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ X : ℕ in atTop, ∃ q : ℕ,
      q.Prime ∧ 2*X < q^5 ∧ q^4 < X ∧
      (X:ℝ)^(3/4:ℝ) * Real.log X ≤ ((strong K X q).card:ℝ) ∧
      (X:ℝ)^(3/4:ℝ) * Real.log X ≤ ((block X q).card:ℝ) ∧
      (∑ n ∈ block X q, logSmall i j n) ≤ (2-δ) * ((block X q).card:ℝ) * Real.log X := by
  let δ := min (e/120) (1/2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : 2*δ ≤ e/60 := by linarith only [show δ ≤ e/120 from min_le_left _ _]
  refine ⟨δ,hd,lt_of_le_of_lt (min_le_right _ _) (by norm_num),?_⟩
  filter_upwards [eventually_ge_atTop (5:ℕ), A.sizes, hh, estimate hk hj hi hd,volume A ha he]
    with X hx hqX hC hL hV
  obtain ⟨q,hq,hs⟩ := pick A hx he hC
  have hn : 0 ≤ ((block X q).card:ℝ) := Nat.cast_nonneg _
  have hm : (X:ℝ)^(3/4:ℝ) * Real.log X ≤ ((strong K X q).card:ℝ) := by
    linarith only [hV,hs,mul_nonneg (by positivity : 0 ≤ e/60) hn]
  have hsub : strong K X q ⊆ block X q := filter_subset _ _
  refine ⟨q,(mem_primes hq).1,(hqX q hq).2,marker_lt A ha (by omega) hq,hm,
    hm.trans (Nat.cast_le.mpr (card_le_card hsub)),hL q ?_⟩
  linarith only [hs,mul_le_mul_of_nonneg_right hd' hn,
    mul_nonneg (by positivity : 0 ≤ e/2) (Real.rpow_nonneg (Nat.cast_nonneg X) (1-A.b))]

def pairs (i j X q : ℕ) := (block X q).filter fun n =>
  ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ n^2+1 = p*m ∧ n^i < p^j ∧ q ∣ m

theorem include_pairs {K : ℝ} {i j : ℕ} (hk : 1 < K) (hj : 0 < j) (hi : (i:ℝ) < K*j) :
    ∀ᶠ X : ℕ in atTop, ∀ q : ℕ, q.Prime → q^4 < X → strong K X q ⊆ pairs i j X q := by
  filter_upwards [eventually_gt_atTop (1:ℕ), Strip.eventual_transfer hj hi] with X hx ht
  intro q hq hqX n hn
  obtain ⟨hb,hw⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hb,?_⟩
  obtain ⟨hioc,_,_,hd⟩ := mem_filter.mp hb
  unfold SmallFactors at hw
  push Not at hw
  obtain ⟨p,hp,hpx⟩ := hw
  obtain ⟨hpr,⟨m,hm⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hXp : X < p := by
    have h := (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx.le : (1:ℝ) ≤ X)
      hk.le).trans_lt hpx
    rw [Real.rpow_one] at h
    exact_mod_cast h
  have hlt : q < p := (Nat.le_self_pow (by decide : 4 ≠ 0) q).trans_lt (hqX.trans hXp)
  have hqp : ¬ q ∣ p := fun h => ((Nat.prime_dvd_prime_iff_eq hq hpr).mp h).not_lt hlt
  have hqm : q ∣ m := (hq.dvd_mul.mp (hm ▸ hd : q ∣ p*m)).resolve_left hqp
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at hm; omega
  exact ⟨p,m,hpr,hq.one_lt.trans_le (Nat.le_of_dvd hm0 hqm),hm,ht n p (mem_Ioc.mp hioc).2 hpx,hqm⟩

def Common (i j : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ q : ℕ,
    q.Prime ∧ 2*X < q^5 ∧ q^4 < X ∧
    (X:ℝ)^(3/4:ℝ) * Real.log X ≤ ((pairs i j X q).card:ℝ) ∧
    (X:ℝ)^(3/4:ℝ) * Real.log X ≤ ((block X q).card:ℝ) ∧
    (∑ n ∈ block X q, logSmall i j n) ≤ (2-δ) * ((block X q).card:ℝ) * Real.log X

theorem common_of_density (A : Strip) (ha : A.b < 1/4) {K e : ℝ} {i j : ℕ} (hk : 1 < K)
    (hj : 0 < j) (hi : (i:ℝ) < K*j) (he : 0 < e)
    (hh : ∀ᶠ X : ℕ in atTop, e*X ≤ ((A.candidates K X).card:ℝ)) :
    Common i j := by
  obtain ⟨δ,hδ,hδ',hs⟩ := shared A ha hk hj hi he hh
  obtain ⟨x,hx⟩ := eventually_atTop.mp (hs.and (include_pairs hk hj hi))
  refine ⟨δ,hδ,hδ',max 3 x,le_max_left _ _,?_⟩
  intro X hX
  obtain ⟨⟨q,hq,hq5,hq4,hm,hv,hg⟩,ht⟩ := hx X ((le_max_right _ _).trans hX)
  exact ⟨q,hq,hq5,hq4,hm.trans (Nat.cast_le.mpr (card_le_card (ht q hq hq4))),hv,hg⟩

theorem common_pair {i j : ℕ} (h : Common i j) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ n p m q : ℕ,
      X < n ∧ n ≤ 2*X ∧ Even n ∧ p.Prime ∧ 1 < m ∧
      n^2 + 1 = p*m ∧ Squarefree (n^2+1) ∧ n^i < p^j ∧
      q.Prime ∧ q ∣ m ∧ n < q^5 ∧ q^4 < X := by
  obtain ⟨_,_,_,x,hx,hX⟩ := h
  refine ⟨x,hx,?_⟩
  intro X ht
  obtain ⟨q,hq,h5,h4,hm,_⟩ := hX X ht
  have hX' : (1:ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hv := Real.log_pos hX'
  have hpos : 0 < (pairs i j X q).card := by
    exact_mod_cast (show (0:ℝ) < (X:ℝ)^(3/4:ℝ) * Real.log X by positivity).trans_le hm
  obtain ⟨n,hn⟩ := card_pos.mp hpos
  obtain ⟨hb,p,m,hp,hm,he,hl,hd⟩ := mem_filter.mp hn
  obtain ⟨hi,hev,hs,_⟩ := mem_filter.mp hb
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
  exact ⟨n,p,m,q,h1,h2,hev,hp,hm,he,hs,hl,hq,hd,h2.trans_lt h5,h4⟩

end Shared

namespace Profile

namespace Columns

open MeasureTheory

variable {R : Program} {N K ε : ℝ} {G : Price}

theorem Extension.density (h : Extension N K ε R G) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop,
      e * X ≤ ((A.candidates K X).card : ℝ) := by
  have hb := envelope_pos R
  have hp := h.profit
  have he := h.room
  let κ := min (min 1 ((N-7/4)/2)) (min (ε/2) ((gain R/16)/(Real.exp 4 * envelope R)))
  have hN : 0 < N-7/4 := sub_pos.mpr h.lower
  have hk : 0 < κ := by unfold κ; positivity
  have hk1 : κ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hkN : κ ≤ (N-7/4)/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hl : 7/4 < N-κ := by linarith only [hkN,hN]
  have hk2 : κ ≤ ε/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hk3 : κ ≤ (gain R/16)/(Real.exp 4 * envelope R) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hcost : κ * (Real.exp 4 * envelope R) ≤ gain R / 2 * (N-κ-level) / 4 := by
    refine ((le_div_iff₀ (by positivity : 0 < Real.exp 4 * envelope R)).mp hk3).trans ?_
    have hv : 1/2 ≤ N-κ-level := by unfold level; linarith only [hl]
    linarith only [mul_le_mul_of_nonneg_left hv hp.le]
  exact Profile.density_inside hb (by positivity : 0 < gain R / 2) hl
    ((sub_le_self N hk.le).trans_lt h.upper) hk hcost
    (h.good hk.le hk1 hl.le (by linarith only [hk2]))

theorem Extension.common (h : Extension N K ε R G) {a b : ℕ}
    (h1 : 1 < K) (hb : 0 < b) (hK : (a:ℝ) / b < K) : Shared.Common a b := by
  obtain ⟨A,ha,e,he,hd⟩ := h.density
  exact Shared.common_of_density A ha (K := K) h1 hb ((div_lt_iff₀ (by positivity : (0:ℝ) < b)).mp hK) he hd

theorem Extension.fifth (h : Extension N K ε R G) (hK : 1323/1000 < K) :
    ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀, ∃ n p m q : ℕ,
      X < n ∧ n ≤ 2*X ∧ Even n ∧ p.Prime ∧ 1 < m ∧
      n^2 + 1 = p*m ∧ Squarefree (n^2+1) ∧ n^1323 < p^1000 ∧
      q.Prime ∧ q ∣ m ∧ n < q^5 ∧ q^4 < X := by
  exact Shared.common_pair (h.common (by linarith only [hK]) (by decide) (by norm_num; exact hK))

end Columns

end Profile

namespace Profile

namespace Sift

abbrev MeasureFn := Parts → ℝ

def hit (T U : Parts) : ℝ := if T ⊆ U then 1 else 0

def Known (X : ℕ) (P : Parts) (d : ℝ) (F : MeasureFn) (a : ℝ) : Prop :=
  ∃ w : MeasureFn, (∀ U, F U = ∑ T ∈ short X d P, w T * hit T U) ∧
    a = ∑ T ∈ short X d P, w T * mon dens T

variable {X : ℕ} {P Q : Parts} {F G : MeasureFn} {a b d e : ℝ}

lemma Known.congr (h : Known X P d F a) (hf : ∀ U, F U = G U) (ha : a = b) :
    Known X P d G b := by rwa [← funext hf, ← ha]

lemma Known.single {T : Parts} (hs : T ⊆ P) (ht : size X T ≤ d) :
    Known X P d (hit T) (mon dens T) := by
  have hm := short_mem.mpr ⟨hs,ht⟩
  refine ⟨fun U => if U = T then 1 else 0,?_,?_⟩
  · intro U
    simp [ite_mul,hm]
  simp [ite_mul,hm]

lemma Known.const (hd : 0 ≤ d) (v : ℝ) :
    Known X P d (fun _ => v) v := by
  have hm : ∅ ∈ short X d P := short_mem.mpr ⟨empty_subset _, by simpa [size] using hd⟩
  refine ⟨fun T => if T = ∅ then v else 0,?_,?_⟩
  · intro U
    dsimp only
    simp only [ite_mul,zero_mul,sum_ite_eq',hm,ite_true]; simp [hit]
  simp [ite_mul,hm,mon]

lemma Known.smul (h : Known X P d F a) (v : ℝ) :
    Known X P d (fun U => v*F U) (v*a) := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨fun T => v*w T,fun U => by simp only [hw,mul_sum,mul_assoc],
    by rw [mul_sum]; simp only [mul_assoc]⟩

lemma Known.add (h : Known X P d F a) (hg : Known X P d G b) :
    Known X P d (fun U => F U + G U) (a+b) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨u,hu,rfl⟩ := hg
  exact ⟨fun T => w T+u T, fun U => by simp only [hw,hu,add_mul,sum_add_distrib],
    by simp only [add_mul,sum_add_distrib]⟩

lemma Known.sum {ι : Type*} {f : ι → MeasureFn} {c : ι → ℝ} (S : Finset ι)
    (h : ∀ i ∈ S, Known X P d (f i) (c i)) :
    Known X P d (fun U => ∑ i ∈ S, f i U) (∑ i ∈ S, c i) := by
  unfold Known at h
  choose! w hw hc using h
  refine ⟨fun T => ∑ i ∈ S, w i T,?_,?_⟩
  · intro U
    dsimp only
    rw [sum_congr rfl (fun i hi => hw i hi U),sum_comm]
    simp only [sum_mul]
  rw [sum_congr rfl hc,sum_comm]
  simp only [sum_mul]

lemma Known.expand (h : Known X P d F a) (hp : P ⊆ Q) (hd : d ≤ e) :
    Known X Q e F a := by
  obtain ⟨w,hw,rfl⟩ := h
  have hh {T : Parts} (ht : T ∈ short X d P) : T ∈ short X e Q :=
    short_mem.mpr ⟨(short_mem.mp ht).1.trans hp, (short_mem.mp ht).2.trans hd⟩
  exact (Known.sum (f := fun T U => w T * hit T U) (short X d P)
    (fun T ht => (Known.single (short_mem.mp (hh ht)).1 (short_mem.mp (hh ht)).2).smul
      (w T))).congr (fun U => (hw U).symm) rfl

lemma size_join {S T : Parts} (h : Disjoint S T) :
    size X (S ∪ T) = size X S + size X T := sum_union h

lemma hit_union (S T U : Parts) : hit S U * hit T U = hit (S ∪ T) U := by
  simp only [hit, union_subset_iff]
  split <;> simp_all

lemma Known.tensor (h : Known X P d F a) (hg : Known X Q e G b) (hp : Disjoint P Q) :
    Known X (P ∪ Q) (d+e) (fun U => F U*G U) (a*b) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := hg
  simp only [hw,hv,sum_mul_sum]
  apply Known.sum
  intro S hs
  apply Known.sum
  intro T ht
  obtain ⟨hS,hS'⟩ := short_mem.mp hs
  obtain ⟨hT,hT'⟩ := short_mem.mp ht
  have hi := hp.mono hS hT
  have hj : size X (S ∪ T) ≤ d+e := by rw [size_join hi]; exact add_le_add hS' hT'
  apply ((Known.single (union_subset_union hS hT) hj).smul (w S*v T)).congr
  · intro U
    rw [← hit_union]; ring
  rw [mon,prod_union hi]; unfold mon; ring

end Sift

end Profile

namespace Profile

namespace Sift

variable {X : ℕ} {S T : Parts} {d : ℝ}

lemma Known.prod {f : ℕ → MeasureFn} {c : ℕ → ℝ}
    (S : Parts) (h : ∀ p ∈ S, Known X {p} (score X p) (f p) (c p)) :
    Known X S (size X S) (fun U => ∏ p ∈ S, f p U) (mon c S) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa only [mon,prod_empty] using
      (Known.const (P := ∅) (size_nn X ∅) 1)
  | @insert p S hp ih =>
    have ht := (h p (mem_insert_self _ _)).tensor
      (ih fun q hq => h q (mem_insert_of_mem hq)) (disjoint_singleton_left.mpr hp)
    simpa only [singleton_union,mon,prod_insert hp,size,sum_insert hp] using ht

def dev (p : ℕ) (U : Parts) := dens p - hit {p} U

def ct (S U : Parts) := ∏ p ∈ S, dev p U

def variance (p : ℕ) := dens p * (1 - dens p)

lemma deviation (X p : ℕ) : Known X {p} (score X p) (dev p) 0 := by
  have h := Known.single (X := X) (subset_refl ({p} : Parts)) (single_size X p).le
  apply ((Known.const (score_nn X p) (dens p)).add (h.smul (-1))).congr
  · intro U; unfold dev; ring
  simp [mon]

lemma deviation_sq (X p : ℕ) :
    Known X {p} (score X p) (fun U => dev p U ^ 2) (variance p) := by
  have h := Known.single (X := X) (subset_refl ({p} : Parts)) (single_size X p).le
  apply ((Known.const (score_nn X p) (dens p ^ 2)).add (h.smul (1 - 2*dens p))).congr
  · intro U; simp only [dev, hit]; split <;> ring
  simp only [mon,prod_singleton,variance]; ring

lemma dev_mul (X : ℕ) (S T : Parts) :
    Known X (S ∪ T) (size X (S ∪ T)) (fun U => ct S U * ct T U)
      (if S = T then mon variance S else 0) := by
  by_cases h : S = T
  · subst T
    simp only [union_idempotent, ite_true]
    apply (Known.prod (f := fun p U => dev p U ^ 2) S
      (fun p _ => deviation_sq X p)).congr _ rfl
    intro U
    rw [prod_pow, sq]; rfl
  have hd : Disjoint (S \ T) (T \ S) := disjoint_left.mpr fun p hp hp' =>
    (Finset.mem_sdiff.mp hp).2 (Finset.mem_sdiff.mp hp').1
  have hi : Disjoint ((S \ T) ∪ (T \ S)) (S ∩ T) := by
    simp only [disjoint_left, mem_union,Finset.mem_sdiff,mem_inter]; tauto
  have he : (S \ T) ∪ (T \ S) ∪ (S ∩ T) = S ∪ T := by
    ext p; simp only [mem_union,Finset.mem_sdiff,mem_inter]; tauto
  have h1 := Known.prod (f := dev) (c := fun _ => 0) (S \ T) fun p _ => deviation X p
  have h2 := Known.prod (f := dev) (c := fun _ => 0) (T \ S) fun p _ => deviation X p
  have h3 := Known.prod (f := fun p U => dev p U ^ 2) (S ∩ T) fun p _ => deviation_sq X p
  have hc := (h1.tensor h2 hd).tensor h3 hi
  rw [← size_join hd, ← size_join hi, he] at hc
  apply hc.congr
  · intro U
    have ht : ∀ A B : Parts, ct A U =
        (∏ p ∈ A \ B, dev p U) * ∏ p ∈ A ∩ B, dev p U := by
      intro A B
      rw [← prod_union (show Disjoint (A \ B) (A ∩ B) by
        simp only [disjoint_left,Finset.mem_sdiff,mem_inter]; tauto),sdiff_union_inter]; rfl
    rw [ht S T,ht T S,inter_comm T S,prod_pow]; ring
  rw [ite_eq_right h]
  have hne : (S \ T).Nonempty ∨ (T \ S).Nonempty := by
    by_contra! h'
    exact h (Subset.antisymm (sdiff_eq_empty_iff_subset.mp h'.1)
      (sdiff_eq_empty_iff_subset.mp h'.2))
  rcases hne with ⟨p,hp⟩|⟨p,hp⟩ <;> simp [mon,prod_eq_zero hp]

end Sift

end Profile

namespace Profile

namespace Sift

variable {X : ℕ} {P T U : Parts} {t : ℝ}

def Z (X : ℕ) (P : Parts) (t : ℝ) := ∑ S ∈ short X t P, mon dens S

def sel (X : ℕ) (P : Parts) (t : ℝ) (U : Parts) :=
  ((∑ S ∈ short X t P, ct S U) / Z X P t) ^ 2

def cost (X : ℕ) (P : Parts) (t : ℝ) :=
  (∑ S ∈ short X t P, mon variance S) / Z X P t ^ 2

lemma Z_nn (X : ℕ) (P : Parts) (t : ℝ) : 0 ≤ Z X P t :=
  sum_nonneg fun S _ => mon_nn dens_nn S

lemma Z_one (X : ℕ) (P : Parts) (ht : 0 ≤ t) : 1 ≤ Z X P t := by
  have h : ∅ ∈ short X t P := short_mem.mpr ⟨empty_subset _, by simpa [size] using ht⟩
  exact (show 1 ≤ mon dens ∅ by simp [mon]).trans
    (single_le_sum (f := mon dens) (fun S _ => mon_nn dens_nn S) h)

lemma Z_pos (X : ℕ) (P : Parts) (ht : 0 ≤ t) : 0 < Z X P t := by
  exact zero_lt_one.trans_le (Z_one X P ht)

lemma size_both (X : ℕ) (S T : Parts) : size X (S ∪ T) ≤ size X S + size X T := by
  have hu : S ∪ (T \ S) = S ∪ T := by ext x; simp
  have hd : Disjoint S (T \ S) := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  rw [← hu,size_join hd]
  exact add_le_add le_rfl (size_le sdiff_subset)

lemma known_sel (X : ℕ) (P : Parts) (t : ℝ) :
    Known X P (t+t) (sel X P t) (cost X P t) := by
  let M := short X t P
  have hk : Known X P (t+t) (fun U => ∑ S ∈ M, ∑ R ∈ M, ct S U * ct R U)
      (∑ S ∈ M, ∑ R ∈ M, if S = R then mon variance S else 0) := by
    apply Known.sum
    intro S hs
    apply Known.sum
    intro R hr
    obtain ⟨hs1,hs2⟩ := short_mem.mp hs
    obtain ⟨hr1,hr2⟩ := short_mem.mp hr
    exact (dev_mul X S R).expand (union_subset hs1 hr1)
      ((size_both X S R).trans (add_le_add hs2 hr2))
  apply (hk.smul (1 / Z X P t ^ 2)).congr
  · intro U
    simp only [sel, div_pow, M]
    rw [sq (∑ S ∈ short X t P, ct S U),sum_mul_sum]
    ring
  simp only [sum_ite_eq]
  rw [sum_congr (s₂ := M) rfl (g := fun S => mon variance S)
    (fun S hs => ite_eq_left hs)]
  unfold M cost; ring

lemma cost_mul_le (X : ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (ht : 0 ≤ t) :
    cost X P t * Z X P t ≤ 1 := by
  have hz := Z_pos X P ht
  unfold cost
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < Z X P t ^ 2), one_mul,sq]
  apply mul_le_mul_of_nonneg_right _ hz.le
  apply sum_le_sum
  intro S hs
  apply Finset.prod_le_prod₀
  · intro p h
    have hpr := hp p ((short_mem.mp hs).1 h)
    have hρ : (rho p : ℝ) ≤ p := by
      exact_mod_cast (rho_prime_le_two hpr).trans hpr.two_le
    have hd : dens p ≤ 1 := (div_le_one (by exact_mod_cast hpr.pos : (0:ℝ)<p)).mpr hρ
    exact mul_nonneg (dens_nn p) (sub_nonneg.mpr hd)
  intro p h
  unfold variance
  exact mul_le_of_le_one_right (dens_nn p) (sub_le_self _ (dens_nn p))

lemma sel_eq (X : ℕ) (hp : Disjoint P U) (ht : 0 ≤ t) :
    sel X P t U = 1 := by
  have he : (∑ S ∈ short X t P, ct S U) = Z X P t := by
    apply sum_congr rfl
    intro S hs
    apply prod_congr rfl
    intro p h
    have hpu := disjoint_left.mp hp ((short_mem.mp hs).1 h)
    simp [dev,hit,hpu]
  rw [sel,he,div_self (Z_pos X P ht).ne',one_pow]

def price (X : ℕ) (T : Parts) := (level - size X T) / 2

def mask (X : ℕ) (P T U : Parts) :=
  hit T U * sel X (P \ T) (price X T) U

def charge (X : ℕ) (P T : Parts) := mon dens T * cost X (P \ T) (price X T)

lemma mask_known (X : ℕ) (hT : T ⊆ P) :
    Known X P level (mask X P T) (charge X P T) := by
  have hd : Disjoint T (P \ T) := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  have h := (Known.single (X := X) (subset_refl T) (le_refl (size X T))).tensor
    (known_sel X (P \ T) (price X T)) hd
  rw [show T ∪ (P \ T) = P by ext x; simp only [mem_union,Finset.mem_sdiff]; have := @hT x; tauto,
    show size X T + (price X T + price X T) = level by unfold price; ring] at h
  exact h

lemma mask_nn (X : ℕ) (P T U : Parts) : 0 ≤ mask X P T U := by
  exact mul_nonneg (by unfold hit; split <;> norm_num) (sq_nonneg _)

lemma mask_eq (X : ℕ) (h : U ∩ P = T) (ht : size X T ≤ level) :
    mask X P T U = 1 := by
  have hd : Disjoint (P \ T) U := by
    rw [← h]
    simp only [disjoint_left,Finset.mem_sdiff,mem_inter]; tauto
  have hu : T ⊆ U := h ▸ inter_subset_left
  rw [mask,sel_eq X hd (by unfold price; linarith), hit, ite_eq_left hu, one_mul]

end Sift

end Profile

namespace Profile

namespace Sift

variable {X z : ℕ} {P T : Parts} {r v τ ε : ℝ}

def stock (z X : ℕ) (τ : ℝ) := pool z X \ band z X τ

lemma stock_mem {p : ℕ} : p ∈ stock z X τ ↔ p ∈ pool z X ∧ τ < score X p := by
  simp only [stock,Finset.mem_sdiff,band,mem_filter,← not_le]; tauto

lemma stock_sub : stock z X τ ⊆ pool z X := sdiff_subset

def L (X : ℕ) (P : Parts) (v : ℝ) :=
  ∑ S ∈ short X v P, mon dens S * (v - size X S)

lemma Z_mono {Q : Parts} (h : P ⊆ Q) (hr : r ≤ v) : Z X P r ≤ Z X Q v := by
  apply sum_le_sum_of_subset_of_nonneg _ fun S _ _ => mon_nn dens_nn S
  intro S hs
  obtain ⟨h₁,h₂⟩ := short_mem.mp hs
  exact short_mem.mpr ⟨h₁.trans h,h₂.trans hr⟩

lemma short_mono (X : ℕ) (P : Parts) (hr : r ≤ v) : short X r P ⊆ short X v P :=
  fun _ hs => short_mem.mpr ⟨(short_mem.mp hs).1,(short_mem.mp hs).2.trans hr⟩

lemma L_nn (X : ℕ) (P : Parts) (v : ℝ) : 0 ≤ L X P v :=
  sum_nonneg fun _ h => mul_nonneg (mon_nn dens_nn _) (sub_nonneg.mpr (short_mem.mp h).2)

lemma L_lower (X : ℕ) (P : Parts) (hr : r ≤ v) :
    (v - r) * Z X P r ≤ L X P v - L X P r := by
  rw [le_sub_iff_add_le, Z, L, L, mul_sum, ← sum_add_distrib]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (short_mono X P hr)
    (fun S h _ => mul_nonneg (mon_nn dens_nn _) (sub_nonneg.mpr (short_mem.mp h).2)))
  exact sum_le_sum fun S _ => by ring_nf; exact le_rfl

lemma L_upper (X : ℕ) (P : Parts) (hr : r ≤ v) :
    L X P v - L X P r ≤ (v - r) * Z X P v := by
  rw [sub_le_iff_le_add',← sub_le_iff_le_add,Z,L,L,mul_sum,← sum_sub_distrib]
  have he : (∑ S ∈ short X v P, (mon dens S * (v - size X S) - (v-r)*mon dens S)) =
      ∑ S ∈ short X v P, mon dens S * (r - size X S) := by
    apply sum_congr rfl; intros; ring
  rw [he]
  apply sum_le_sum_of_subset_of_nonpos (short_mono X P hr)
  intro S h₁ h₂
  exact mul_nonpos_of_nonneg_of_nonpos (mon_nn dens_nn S)
    (sub_nonpos.mpr (le_of_not_ge (fun h => h₂ (short_mem.mpr ⟨(short_mem.mp h₁).1,h⟩))))

lemma L_le (X : ℕ) (P : Parts) (hv : v ≤ 1) : L X P v ≤ Z X P 1 := by
  apply le_trans _ (Z_mono (X := X) (subset_refl P) hv)
  exact sum_le_sum fun S _ => mul_le_of_le_one_right (mon_nn dens_nn S)
    ((sub_le_self _ (size_nn X S)).trans hv)

lemma stock_mass (z : ℕ) (hτ : 0 < τ) (hτ' : τ ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ v ≤ (1 : ℝ), ∀ T ∈ short X v (stock z X τ),
      |term X (wt X) v (stock z X τ) T - (v - size X T)| ≤ 4*τ := by
  filter_upwards [mass_bound z hτ, vanishing z hτ] with X hmass hvan
  intro v hv T ht
  obtain ⟨hT,hs⟩ := short_mem.mp ht
  let r := v - size X T
  have hr := hmass r (sub_nonneg.mpr hs) ((sub_le_self _ (size_nn X T)).trans hv)
  let Q := (stock z X τ \ T).filter (fun p => score X p ≤ r)
  have hu : Q ⊆ band z X r := fun p hp => by
    obtain ⟨haa,hbb⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨stock_sub (mem_sdiff.mp haa).1,hbb⟩
  have hl : band z X r ⊆ Q ∪ band z X τ ∪ T := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    by_cases hc : p ∈ T
    · exact mem_union_right _ hc
    apply mem_union_left
    by_cases hd : p ∈ band z X τ
    · exact mem_union_right _ hd
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,hd⟩,hc⟩,hb⟩)
  have hup := sum_le_sum_of_subset_of_nonneg hu fun p _ _ => wt_nn X p
  have hlo := sum_le_sum_of_subset_of_nonneg hl fun p _ _ => wt_nn X p
  have he := (abs_le.mp (hmass τ hτ.le hτ')).2
  unfold mass at hr he
  have ht' := hvan T (hT.trans stock_sub) (hs.trans hv)
  change |(∑ p ∈ Q, wt X p) - r| ≤ 4*τ
  rw [abs_le] at hr ⊢
  constructor <;> linarith only [hr.1,hr.2,hup,hlo,he,ht',hτ,union_le X Q (band z X τ),
    union_le X (Q ∪ band z X τ) T]

lemma moment (h : ∀ T ∈ short X v P,
    |term X (wt X) v P T - (v - size X T)| ≤ ε) :
    |v * Z X P v - 2 * L X P v| ≤ ε * Z X P v := by
  have hi := inc_with X dens v P (fun _ => 1) (score X)
  simp only [one_mul, mul_one,show (fun p => dens p * score X p) = wt X from
    funext fun p => mul_comm _ _] at hi
  have he : v * Z X P v - 2 * L X P v =
      ∑ S ∈ short X v P, mon dens S * (term X (wt X) v P S - (v - size X S)) := by
    simp only [mul_sub (mon dens _),sum_sub_distrib]
    rw [← hi]
    unfold Z L
    rw [mul_sum,mul_sum]
    simp only [← sum_sub_distrib, size]
    apply sum_congr rfl; intros; ring
  rw [he,Z,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hs => ?_)
  rw [abs_mul,abs_of_nonneg (mon_nn dens_nn S),mul_comm ε]
  exact mul_le_mul_of_nonneg_left (h S hs) (mon_nn dens_nn S)

end Sift

end Profile

namespace Profile

namespace Sift

variable {X : ℕ} {P : Parts} {τ a x y : ℝ}

def approx (X : ℕ) (P : Parts) (τ : ℝ) :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |x * Z X P x - 2 * L X P x| ≤ 4*τ * Z X P x

lemma approx.global (h : approx X P τ) (ht : 0 < τ) (hx : 0 ≤ x) (h₁ : x ≤ 1) :
    |x ^ 2 * Z X P x - 2*x*L X P x| ≤ 4*τ * Z X P 1 := by
  rw [show x ^ 2 * Z X P x - 2*x*L X P x = x * (x * Z X P x - 2*L X P x)
    by ring, abs_mul,abs_of_nonneg hx]
  apply (mul_le_of_le_one_left (abs_nonneg _) h₁).trans
  exact (h x hx h₁).trans (mul_le_mul_of_nonneg_left (Z_mono (subset_refl P) h₁) (by positivity))

set_option maxHeartbeats 800000 in
lemma approx.step (h : approx X P τ) (ht : 0 < τ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) (hstep : y-x ≤ τ) :
    |x^2 * L X P y - y^2 * L X P x| ≤ (y-x) * (5*τ*Z X P 1) := by
  have hx' := hxy.trans hy
  have h₁ := h.global ht hx hx'
  have h₂ := h.global ht (hx.trans hxy) hy
  have hn := sub_nonneg.mpr hxy
  have hz (u : ℝ) (hu : u ≤ 1) : (y-x) * L X P u ≤ τ * Z X P 1 :=
    mul_le_mul hstep (L_le X P hu) (L_nn _ _ _) ht.le
  rw [abs_le] at h₁ h₂ ⊢
  constructor
  · have lo : -(5*τ*Z X P 1) ≤ x^2*Z X P x - (x+y)*L X P x := by
      linarith only [h₁.1, hz x hx']
    linarith only [mul_le_mul_of_nonneg_left lo hn,
      mul_le_mul_of_nonneg_left (L_lower X P hxy) (sq_nonneg x)]
  have hi : y^2*Z X P y - (x+y)*L X P y ≤ 5*τ*Z X P 1 := by
    linarith only [h₂.2,hz y hy]
  linarith only [mul_le_mul_of_nonneg_left hi hn,
    mul_le_mul_of_nonneg_left (L_upper X P hxy) (sq_nonneg y)]

lemma approx.ratio_step (h : approx X P τ) (ht : 0 < τ) (ha : 0 < a)
    (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hstep : y-x ≤ τ) :
    |L X P y / y^2 - L X P x / x^2| ≤ (y-x) * (5*τ*Z X P 1 / a^4) := by
  have hx' := ha.trans_le hx
  have hy' := hx'.trans_le hxy
  have hz := Z_pos X P (by norm_num : (0:ℝ) ≤ 1)
  rw [div_sub_div _ _ (by positivity) (by positivity), abs_div, abs_of_pos (by positivity :
    0 < y^2*x^2),mul_comm (L X P y),← mul_div_assoc]
  apply le_trans (div_le_div_of_nonneg_right (h.step ht hx'.le hxy hy hstep) (by positivity))
  apply div_le_div_of_nonneg_left (by have := sub_nonneg.mpr hxy; positivity) (by positivity)
  rw [show a^4=a^2*a^2 by ring]
  exact mul_le_mul (pow_le_pow_left₀ ha.le (hx.trans hxy) 2) (pow_le_pow_left₀ ha.le hx 2)
    (sq_nonneg _) (sq_nonneg _)

lemma interval_steps (f : ℝ → ℝ) (c : ℝ) (ht : 0 < τ)
    (hl : ∀ x y, a ≤ x → x ≤ y → y ≤ (1:ℝ) → y-x ≤ τ →
      |f y - f x| ≤ (y-x)*c) (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    |f y - f x| ≤ (y-x)*c := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((y-x)/τ)
  have he := (div_le_iff₀ ht).mp hn
  clear hn
  induction n generalizing y with
  | zero =>
    exact hl x y hx hxy hy (by simp at he; linarith)
  | succ n ih =>
    rcases le_or_gt (y-x) τ with h|h
    · exact hl x y hx hxy hy h
    have h1 := ih (y := y-τ) (by linarith) (by linarith) (by push_cast at he; linarith)
    have h2 := hl (y-τ) y (by linarith) (by linarith) hy (by linarith)
    have h3 := abs_sub_le (f y) (f (y-τ)) (f x)
    linarith only [h1,h2,h3]

lemma approx.ratio (h : approx X P τ) (ht : 0 < τ) (ha : 0 < a)
    (hx : a ≤ x) (hx' : x ≤ 1) :
    |L X P 1 - L X P x / x^2| ≤ 5*τ*Z X P 1 / a^4 := by
  have he := interval_steps (fun u => L X P u / u^2) (5*τ*Z X P 1 / a^4) ht
    (fun _ _ => h.ratio_step ht ha) hx hx' le_rfl
  simp only [one_pow,div_one] at he
  have hz := Z_nn X P 1
  exact he.trans (mul_le_of_le_one_left (by positivity) (by linarith))

end Sift

end Profile

namespace Profile

namespace Sift

variable {X : ℕ} {P : Parts} {τ a x : ℝ}

set_option maxHeartbeats 800000 in
lemma approx.linear_main (h : approx X P τ) (ht : 0 < τ) (ha : 0 < a)
    (hs : 18*τ ≤ a^6) (hx : a ≤ x) (hx' : x ≤ 1) :
    |Z X P x - x * Z X P 1| ≤ a * Z X P 1 := by
  have hxp := ha.trans_le hx
  have hz := Z_pos X P (by norm_num : (0:ℝ) ≤ 1)
  have hn := Z_mono (X := X) (subset_refl P) hx'
  have h1 := h x hxp.le hx'
  have h2 := h 1 zero_le_one le_rfl
  have h3 := h.ratio ht ha hx hx'
  have h4 : |x^2 * L X P 1 - L X P x| ≤ 5*τ*Z X P 1 / a^4 := by
    rw [show x^2 * L X P 1 - L X P x = x^2 * (L X P 1 - L X P x / x^2)
      by field_simp, abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hxp.le hx')).trans h3
  have h5 := h1.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have h6 : |x^2 * (1 * Z X P 1 - 2 * L X P 1)| ≤ 4*τ * Z X P 1 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hxp.le hx')).trans h2
  have h7 : x * |Z X P x - x * Z X P 1| ≤ 8*τ*Z X P 1 + 2 * (5*τ*Z X P 1 / a^4) := by
    rw [← abs_of_pos hxp,← abs_mul,abs_of_pos hxp,abs_le]
    rw [abs_le] at h4 h5 h6
    constructor <;> linarith only [h4.1,h4.2,h5.1,h5.2,h6.1,h6.2]
  apply le_of_mul_le_mul_left _ hxp
  apply h7.trans
  apply le_of_mul_le_mul_right _ (show 0 < a^4 by positivity)
  rw [add_mul,mul_assoc (2:ℝ),div_mul_cancel₀ _ (by positivity : a^4 ≠ 0)]
  have hu : a^4 ≤ 1 := pow_le_one₀ ha.le (hx.trans hx')
  have hv := mul_le_of_le_one_right (by positivity : 0 ≤ 8*τ*Z X P 1) hu
  have hw := mul_le_mul_of_nonneg_right hs hz.le
  have he := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ a^5 * Z X P 1)
  linarith only [hv,hw,he]

lemma approx.linear (h : approx X P τ) (ht : 0 < τ) (ha : 0 < a)
    (ha' : a ≤ 1) (hs : 18*τ ≤ a^6) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    |Z X P x - x * Z X P 1| ≤ 2*a * Z X P 1 := by
  have hz := Z_nn X P 1
  rcases le_total a x with hl|hl
  · exact (h.linear_main ht ha hs hl hx').trans (by nlinarith)
  have hk := Z_mono (X := X) (subset_refl P) hl
  have he := abs_le.mp (h.linear_main ht ha hs le_rfl ha')
  rw [abs_le]
  constructor <;> nlinarith [Z_nn X P x]

def regular (X : ℕ) (P : Parts) (ε : ℝ) :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |Z X P x - x * Z X P 1| ≤ ε * Z X P 1

theorem regular_stock (z : ℕ) (ht : 0 < τ) (ht' : τ ≤ 1) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hs : 18*τ ≤ (ε/2)^6) :
    ∀ᶠ X : ℕ in atTop, regular X (stock z X τ) ε := by
  filter_upwards [stock_mass z ht ht'] with X hm
  have h : approx X (stock z X τ) τ := fun _ _ h₁ => moment (hm _ h₁)
  intro x hx hx'
  simpa only [show 2*(ε/2) = ε by ring] using h.linear ht (half_pos he) (by linarith) hs hx hx'

end Sift

end Profile

namespace Profile

namespace Sift

variable {X z p : ℕ} {P T : Parts} {τ v ε : ℝ}

lemma Z_point (X : ℕ) (v : ℝ) (hp : p ∈ P) :
    (∑ S ∈ short X v P, if p ∈ S then mon dens S else 0) =
      dens p * Z X (P.erase p) (v - score X p) := by
  classical
  rw [← sum_filter,Z,mul_sum]
  apply sum_nbij' (fun S => S.erase p) (insert p)
  · intro S hs
    obtain ⟨ht,hp'⟩ := mem_filter.mp hs
    obtain ⟨ha,hb⟩ := short_mem.mp ht
    have he : size X (S.erase p) + score X p = size X S := sum_erase_add _ _ hp'
    exact short_mem.mpr ⟨erase_subset_erase _ ha, le_sub_iff_add_le.mpr (he.trans_le hb)⟩
  · intro S hs
    obtain ⟨ha,hb⟩ := short_mem.mp hs
    have hn : p ∉ S := fun h => notMem_erase p P (ha h)
    have he : size X (insert p S) = score X p + size X S := sum_insert hn
    exact mem_filter.mpr ⟨short_mem.mpr ⟨insert_subset hp (ha.trans (erase_subset _ _)),
      he.trans_le (le_sub_iff_add_le'.mp hb)⟩,mem_insert_self _ _⟩
  · intro S hs; exact insert_erase (mem_filter.mp hs).2
  · intro S hs; exact erase_insert (fun h => notMem_erase p P ((short_mem.mp hs).1 h))
  · intro S hs
    have hp' := (mem_filter.mp hs).2
    exact (mul_prod_erase _ dens hp').symm

lemma Z_remove (X : ℕ) (v : ℝ) (hT : T ⊆ P) :
    Z X P v ≤ Z X (P \ T) v + (∑ p ∈ T, dens p) * Z X P v := by
  let A := short X v P
  have h₁ : Z X (P \ T) v =
      ∑ S ∈ A, if S ⊆ P \ T then mon dens S else 0 := by
    rw [← sum_filter]
    unfold Z
    apply sum_congr _ fun _ _ => rfl
    ext S
    simp only [A,mem_filter,short_mem]
    exact ⟨fun ⟨a,b⟩ => ⟨⟨a.trans sdiff_subset,b⟩,a⟩,fun ⟨⟨_,b⟩,a⟩ => ⟨a,b⟩⟩
  have h₂ : (∑ S ∈ A, ∑ p ∈ T, if p ∈ S then mon dens S else 0) ≤
      (∑ p ∈ T, dens p) * Z X P v := by
    rw [sum_comm,sum_mul]
    refine sum_le_sum fun p hp => ?_
    rw [Z_point X v (hT hp)]
    exact mul_le_mul_of_nonneg_left
      (Z_mono (erase_subset _ _) (sub_le_self _ (score_nn X p))) (dens_nn p)
  apply le_trans _ (add_le_add le_rfl h₂)
  rw [h₁,← sum_add_distrib]
  refine sum_le_sum fun S hs => ?_
  have hi (p : ℕ) (_ : p ∈ T) : 0 ≤ if p ∈ S then mon dens S else 0 :=
    ite_nonneg (mon_nn dens_nn _) le_rfl
  split
  · exact le_add_of_nonneg_right (sum_nonneg hi)
  next h =>
    obtain ⟨p,hp,hp'⟩ := not_subset.mp h
    have ht : p ∈ T := by_contra fun hn => hp' (mem_sdiff.mpr ⟨(short_mem.mp hs).1 hp,hn⟩)
    simpa only [ite_eq_left hp,zero_add] using single_le_sum hi ht

lemma stock_removal (z : ℕ) (ht : 0 < τ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ T ⊆ stock z X τ, size X T ≤ 1 → ∀ v : ℝ, v ≤ 1 →
      Z X (stock z X τ) v ≤ Z X (stock z X τ \ T) v + ε * Z X (stock z X τ) 1 := by
  filter_upwards [vanishing z (mul_pos ht he)] with X h
  intro T hs hv v hv'
  apply (Z_remove X v hs).trans
  apply add_le_add le_rfl
  refine mul_le_mul ?_ (Z_mono (subset_refl _) hv') (Z_nn _ _ _) he.le
  apply le_of_mul_le_mul_left _ ht
  rw [mul_sum]
  apply le_trans _ (h T (hs.trans stock_sub) hv)
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
    (stock_mem.mp (hs hp)).2.le (dens_nn _)

def adequate (X : ℕ) (P : Parts) (ε : ℝ) :=
  ∀ T ⊆ P, size X T ≤ 1 → ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
    (v - 2*ε) * Z X P 1 ≤ Z X (P \ T) v ∧ Z X (P \ T) v ≤ (v+ε) * Z X P 1

theorem adequate_stock (z : ℕ) (ht : 0 < τ) (ht' : τ ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : 18*τ ≤ (ε/2)^6) :
    ∀ᶠ X : ℕ in atTop, adequate X (stock z X τ) ε := by
  filter_upwards [regular_stock z ht ht' he he' hs, stock_removal z ht he] with X hr hu
  intro T hT hT' v hv hv'
  have h := abs_le.mp (hr v hv hv')
  constructor
  · linarith only [h.1,hu T hT hT' v hv']
  apply (Z_mono sdiff_subset le_rfl).trans
  linarith only [h.2]

end Sift

end Profile

namespace Profile

namespace Sift

variable {z X m : ℕ} {τ C D : ℝ} {P T U : Parts} {F w : MeasureFn}

lemma stock_card (h : U ⊆ stock z X τ) (hU : size X U ≤ 1)
    (ht : 0 < τ) (hm : 1/τ ≤ m) : U.card ≤ m := by
  have hb : (U.card:ℝ) * τ ≤ size X U := by
    simpa [size] using (sum_le_sum (s := U) (f := fun _ => τ) (g := score X)
      fun p hp => (stock_mem.mp (h hp)).2.le)
  exact_mod_cast ((le_div_iff₀ ht).mpr (hb.trans hU)).trans hm

lemma stock_total (z : ℕ) (ht : 0 < τ) :
    ∀ᶠ X : ℕ in atTop, (∑ p ∈ stock z X τ, dens p) ≤ Real.exp 4 / τ := by
  filter_upwards [pool_total z] with X hx
  rw [le_div_iff₀ ht,sum_mul]
  apply le_trans _ hx
  let I := (stock z X τ).image (fun p => ({p} : Parts))
  have hs : I ⊆ (pool z X).powerset := by
    intro A h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (singleton_subset_iff.mpr (stock_sub hp))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun S _ _ => mon_nn (wt_nn X) S))
  rw [show I = _ from rfl, sum_image (by intro p _ q _ h; simpa using h)]
  refine sum_le_sum fun p hp => ?_
  simpa [mon, wt,mul_comm] using
    (mul_le_mul_of_nonneg_right (stock_mem.mp hp).2.le (dens_nn p))

lemma sel_upper {t : ℝ} (ht : 0 ≤ t) (hp : ∑ p ∈ P, dens p ≤ D)
    (hu : U.card ≤ m) : sel X P t U ≤ (Real.exp (D+m))^2 := by
  let f := fun p => dens p + if p ∈ U then (1:ℝ) else 0
  have hn (p : ℕ) : 0 ≤ f p := add_nonneg (dens_nn _) (ite_nonneg zero_le_one le_rfl)
  have hh : (∑ p ∈ P, f p) ≤ D+m := by
    unfold f
    rw [sum_add_distrib,← sum_filter]
    apply add_le_add hp
    have hs : (P.filter (· ∈ U)) ⊆ U := fun _ h => (mem_filter.mp h).2
    simpa using (show ((P.filter (· ∈ U)).card:ℝ) ≤ m by
      exact_mod_cast (card_le_card hs).trans hu)
  have he : |∑ S ∈ short X t P, ct S U| ≤ Real.exp (D+m) := by
    apply le_trans _ (Real.exp_le_exp.mpr hh)
    apply le_trans _ (mon_total hn _)
    have hs : short X t P ⊆ P.powerset := filter_subset _ _
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun S _ _ => mon_nn hn S))
    refine sum_le_sum fun S _ => ?_
    rw [ct,Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun p _ => ?_
    apply (abs_sub _ _).trans
    simp [f, hit, abs_of_nonneg (dens_nn p),abs_ite]
  unfold sel
  rw [← sq_abs,abs_div,abs_of_pos (Z_pos X P ht)]
  exact pow_le_pow_left₀ (by have := Z_pos X P ht; positivity)
    ((div_le_self (abs_nonneg _) (Z_one X P ht)).trans he) _

lemma sum_hit (s : Finset Parts) (w : MeasureFn) (U : Parts) :
    (∑ T ∈ s, w T * hit T U) = ∑ T ∈ s ∩ U.powerset, w T := by
  simp only [hit,mul_ite,mul_zero,mul_one,← sum_filter]
  apply sum_congr _ fun _ _ => rfl
  ext; simp

lemma triangular (hw : ∀ U, F U = ∑ T ∈ short X level P, w T * hit T U)
    (hu : U ∈ short X level P) : F U = ∑ T ∈ U.powerset, w T := by
  rw [hw, sum_hit, inter_eq_right.mpr]
  intro T ht
  obtain ⟨hs,hv⟩ := short_mem.mp hu
  have ht' := mem_powerset.mp ht
  exact short_mem.mpr ⟨ht'.trans hs, (size_le ht').trans hv⟩

lemma coefficient_cap (hC : 0 ≤ C) (hw : ∀ U, F U = ∑ T ∈ short X level P, w T * hit T U)
    (hf : ∀ U ∈ short X level P, |F U| ≤ C) (hr : U ∈ short X level P)
    (hm : U.card ≤ m) : |w U| ≤ C * (1+(2:ℝ)^m)^U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have hp : U ∈ U.powerset := mem_powerset.mpr (subset_refl _)
    have he := triangular hw hr
    rw [← add_sum_erase U.powerset _ hp] at he
    by_cases hc : U.card = 0
    · have h0 := hf U hr
      rw [triangular hw hr] at h0
      simpa [card_eq_zero.mp hc] using h0
    have hle : |∑ S ∈ U.powerset.erase U, w S| ≤ 2^m * (C * (1+2^m)^(U.card-1)) := by
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply le_trans (b := ∑ _S ∈ U.powerset.erase U, C * (1+(2:ℝ)^m)^(U.card-1))
      · refine sum_le_sum fun S hs => ?_
        have hsub := mem_powerset.mp (mem_erase.mp hs).2
        have hl : S ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,(mem_erase.mp hs).1⟩
        have hlt := card_lt_card hl
        have hs' := short_mem.mpr ⟨hsub.trans (short_mem.mp hr).1,
          (size_le hsub).trans (short_mem.mp hr).2⟩
        exact (ih S hl hs' (by omega)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by simp) (by omega)) hC)
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hs := card_le_card (erase_subset U U.powerset)
      rw [card_powerset] at hs
      exact_mod_cast hs.trans (Nat.pow_le_pow_right (by decide) hm)
    have hsum := abs_sub (F U) (∑ S ∈ U.powerset.erase U, w S)
    rw [he,add_sub_cancel_right,← he] at hsum
    apply (hsum.trans (add_le_add (hf U hr) hle)).trans
    have hb : C ≤ C * (1+(2:ℝ)^m)^(U.card-1) :=
      le_mul_of_one_le_right hC (one_le_pow₀ (by simp))
    nth_rw 2 [show U.card = U.card-1+1 by omega]
    rw [pow_succ]
    linarith only [hb]

end Sift

end Profile

namespace Profile

namespace Sift

variable {z X m : ℕ} {τ C D a : ℝ} {P U T : Parts} {F w : MeasureFn}

def evaluate (X : ℕ) (f : MeasureFn) (U : Parts) :=
  ∑ T ∈ short X level U, mon (score X) T * f T

structure Represents (z X : ℕ) (F : MeasureFn) (bound a : ℝ) (f : MeasureFn) : Prop where
  bounded : ∀ T ∈ short X level (pool z X), |f T| ≤ bound
  eq : ∀ U ⊆ pool z X, evaluate X f U = F U
  mass : model z X f = a

def encode (z X : ℕ) (τ : ℝ) (w : MeasureFn) (T : Parts) :=
  if T ⊆ stock z X τ then w T / mon (score X) T else 0

lemma score_lower (ht : 0 < τ) (ht' : τ ≤ 1) (hs : T ⊆ stock z X τ) (hc : T.card ≤ m) :
    τ^m ≤ mon (score X) T := by
  apply (pow_le_pow_of_le_one ht.le ht' hc).trans
  rw [← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => ht.le) fun p hp => (stock_mem.mp (hs hp)).2.le

lemma encode_eq (ht : 0 < τ) (ht' : τ ≤ 1) (z X : ℕ) (w : MeasureFn) (T : Parts) :
    mon (score X) T * encode z X τ w T = if T ⊆ stock z X τ then w T else 0 := by
  unfold encode
  split
  next h =>
    have hpos := lt_of_lt_of_le (pow_pos ht _) (score_lower ht ht' h (le_refl T.card))
    rw [mul_div_cancel₀ _ hpos.ne']
  simp

lemma encode_mean (ht : 0 < τ) (ht' : τ ≤ 1) (z X : ℕ) (w : MeasureFn) :
    model z X (encode z X τ w) = ∑ T ∈ short X level (stock z X τ), w T * mon dens T := by
  have he : short X level (stock z X τ) =
      (short X level (pool z X)).filter (· ⊆ stock z X τ) := by
    ext T
    simp only [mem_filter,short_mem]
    exact ⟨fun h => ⟨⟨h.1.trans stock_sub,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [model,he,sum_filter]
  refine sum_congr rfl fun T _ => ?_
  rw [show mon (wt X) T = mon (score X) T * mon dens T by simp [mon,wt,prod_mul_distrib],
    mul_right_comm,encode_eq ht ht',ite_mul,zero_mul]

lemma encode_eval (ht : 0 < τ) (ht' : τ ≤ 1) (z X : ℕ) (w : MeasureFn) (U : Parts) :
    evaluate X (encode z X τ w) U =
    ∑ T ∈ short X level (stock z X τ), w T * hit T U := by
  rw [evaluate,sum_hit]
  simp only [encode_eq ht ht',← sum_filter]
  apply sum_congr _ fun _ _ => rfl
  ext T
  simp only [mem_filter,mem_inter,mem_powerset,short_mem]
  tauto

def coeffLimit (C τ : ℝ) (m : ℕ) := C * (1+(2:ℝ)^m)^m / τ^m

lemma Known.encode_bound (hk : Known X (stock z X τ) level F a)
    (ht : 0 < τ) (ht' : τ ≤ 1) (hm : 1/τ ≤ m) (hC : 0 ≤ C)
    (hf : ∀ U ∈ short X level (stock z X τ), |F U| ≤ C) :
    ∃ f, Represents z X F (coeffLimit C τ m) a f := by
  obtain ⟨w,hw,ha⟩ := hk
  refine ⟨encode z X τ w,?_,fun U _ => (encode_eval ht ht' z X w U).trans (hw U).symm,
    (encode_mean ht ht' z X w).trans ha.symm⟩
  intro T hT
  unfold encode coeffLimit
  split
  next hs =>
    have hu := (short_mem.mp hT).2
    have hc := stock_card hs (hu.trans (by norm_num [level])) ht hm
    have hl := score_lower ht ht' hs hc
    have hp := lt_of_lt_of_le (pow_pos ht m) hl
    rw [abs_div,abs_of_pos hp]
    apply le_trans (div_le_div_of_nonneg_right
      (coefficient_cap hC hw hf (short_mem.mpr ⟨hs,hu⟩) hc) hp.le)
    refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hl) ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) hc) hC) (by positivity)
  rw [abs_zero]
  positivity

end Sift

end Profile

namespace Profile

namespace Sift

variable {z X m : ℕ} {τ C D a ε : ℝ} {P U T : Parts} {H : MeasureFn}

def reward (X : ℕ) (ε : ℝ) (H : MeasureFn) (T : Parts) :=
  max 0 (price X T - 2*ε) * H T

def cover (X : ℕ) (P : Parts) (ε : ℝ) (H : MeasureFn) (U : Parts) :=
  ∑ T ∈ short X level P, reward X ε H T * mask X P T U

def payment (X : ℕ) (P : Parts) (ε : ℝ) (H : MeasureFn) :=
  ∑ T ∈ short X level P, reward X ε H T * charge X P T

def expense (X : ℕ) (P : Parts) (H : MeasureFn) :=
  ∑ T ∈ short X level P, H T * mon dens T

lemma cover_known (X : ℕ) (P : Parts) (ε : ℝ) (H : MeasureFn) :
    Known X P level (cover X P ε H) (payment X P ε H) := by
  exact Known.sum (f := fun T U => reward X ε H T * mask X P T U) _
    (fun T ht => (mask_known X (short_mem.mp ht).1).smul _)

lemma cover_nn (X : ℕ) (P U : Parts) (ε : ℝ) (hh : ∀ T, 0 ≤ H T) :
    0 ≤ cover X P ε H U :=
  sum_nonneg fun T _ => mul_nonneg (mul_nonneg (le_max_left _ _) (hh T)) (mask_nn _ _ _ _)

lemma cover_ge (X : ℕ) (P U : Parts) (ε : ℝ) (hh : ∀ T, 0 ≤ H T)
    (hu : size X (U ∩ P) ≤ level) : reward X ε H (U ∩ P) ≤ cover X P ε H U := by
  have ha : U ∩ P ∈ short X level P := short_mem.mpr ⟨inter_subset_right,hu⟩
  have h := single_le_sum (f := fun T => reward X ε H T * mask X P T U)
    (fun T _ => mul_nonneg (mul_nonneg (le_max_left _ _) (hh T)) (mask_nn _ _ _ _)) ha
  rwa [mask_eq X rfl hu,mul_one] at h

lemma price_bounds (hv : size X T ≤ level) : 0 ≤ price X T ∧ price X T ≤ 1 := by
  unfold price level at *
  constructor <;> linarith [size_nn X T]

lemma payment_le (hp : ∀ p ∈ P, Nat.Prime p) (had : adequate X P ε) (hh : ∀ T, 0 ≤ H T) :
    payment X P ε H * Z X P 1 ≤ expense X P H := by
  unfold payment expense
  rw [sum_mul]
  apply sum_le_sum
  intro T ht
  obtain ⟨ha,hb⟩ := short_mem.mp ht
  obtain ⟨ht0,ht1⟩ := price_bounds hb
  have hz := (had T ha (hb.trans (by norm_num [level])) _ ht0 ht1).1
  have hc := cost_mul_le X (P := P \ T) (fun p h => hp p (mem_sdiff.mp h).1) ht0
  let θ := max 0 (price X T - 2*ε)
  have hl : θ * Z X P 1 ≤ Z X (P \ T) (price X T) := by
    unfold θ
    rw [max_mul_of_nonneg _ _ (Z_nn X P 1),zero_mul]
    exact max_le (Z_nn _ _ _) hz
  have hh' : cost X (P \ T) (price X T) * (θ * Z X P 1) ≤ 1 := by
    rcases le_total 0 (cost X (P \ T) (price X T)) with h|h
    · exact (mul_le_mul_of_nonneg_left hl h).trans hc
    exact (mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (le_max_left _ _) (Z_nn X P 1))).trans
      zero_le_one
  apply le_trans _ (mul_le_of_le_one_right (mul_nonneg (hh T) (mon_nn dens_nn T)) hh')
  unfold θ reward charge
  exact le_of_eq (by ring)

def coverLimit (C D : ℝ) (m : ℕ) := (2:ℝ)^m * (C * (Real.exp (D+m))^2)

lemma cover_bound (hp : (∑ p ∈ P, dens p) ≤ D) (hm : U.card ≤ m) (he : 0 ≤ ε)
    (hh : ∀ T, 0 ≤ H T) (hc : ∀ T, H T ≤ C) :
    |cover X P ε H U| ≤ coverLimit C D m := by
  have hC := (hh ∅).trans (hc ∅)
  rw [abs_of_nonneg (cover_nn X P U ε hh)]
  let f := fun T => reward X ε H T * sel X (P \ T) (price X T) U
  have heq : cover X P ε H U = ∑ T ∈ short X level P ∩ U.powerset, f T := by
    rw [← sum_hit]
    apply sum_congr rfl
    intro T _
    unfold f mask; ring
  rw [heq]
  apply le_trans (b := ∑ _T ∈ short X level P ∩ U.powerset, C * (Real.exp (D+m))^2)
  · refine sum_le_sum fun T ht => ?_
    obtain ⟨h₁,h₂⟩ := price_bounds (short_mem.mp (mem_inter.mp ht).1).2
    have hp' := (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := P) (t := T))
      (fun p _ _ => dens_nn p)).trans hp
    refine mul_le_mul ?_ (sel_upper h₁ hp' hm) (sq_nonneg _) hC
    exact (mul_le_of_le_one_left (hh T) (max_le zero_le_one (by linarith))).trans (hc T)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs := card_le_card (inter_subset_right (s₁ := short X level P) (s₂ := U.powerset))
  rw [card_powerset] at hs
  exact_mod_cast hs.trans (Nat.pow_le_pow_right (by decide) hm)

theorem cover_represents (z : ℕ) (ht : 0 < τ) (ht' : τ ≤ 1) (he : 0 ≤ ε) (hC : 0 ≤ C)
    (hm : 1/τ ≤ m) :
    ∀ᶠ X : ℕ in atTop, ∀ H : MeasureFn, (∀ T, 0 ≤ H T) → (∀ T, H T ≤ C) →
    ∃ f, Represents z X (cover X (stock z X τ) ε H)
      (coeffLimit (coverLimit C (Real.exp 4/τ) m) τ m) (payment X (stock z X τ) ε H) f := by
  filter_upwards [stock_total z ht] with X hx
  intro H hh hc
  apply (cover_known X (stock z X τ) ε H).encode_bound ht ht' hm
    (by unfold coverLimit; positivity)
  intro U hu
  obtain ⟨ha,hb⟩ := short_mem.mp hu
  exact cover_bound hx (stock_card ha (hb.trans (by norm_num [level])) ht hm) he hh hc

end Sift

end Profile

namespace Profile

namespace Sift

variable {z X p : ℕ} {τ C : ℝ} {P U T : Parts}

def dust (X : ℕ) (τ : ℝ) (U : Parts) := size X (U.filter (fun p => score X p ≤ τ))

def atom (X : ℕ) (τ : ℝ) (T : Parts) : ℝ :=
  if T.card = 1 ∧ size X T ≤ τ then 1 else 0

lemma atom_bd (X : ℕ) (τ : ℝ) (T : Parts) : |atom X τ T| ≤ 1 := by
  unfold atom; split <;> norm_num

lemma atom_formula (X : ℕ) (ht : τ ≤ level) (U : Parts) (w : ℕ → ℝ) :
    (∑ T ∈ short X level U, mon w T * atom X τ T) =
      ∑ p ∈ U.filter (fun p => score X p ≤ τ), w p := by
  simp only [atom,mul_ite,mul_one,mul_zero,← sum_filter]
  symm
  apply sum_nbij (fun p => ({p} : Parts))
  · intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨short_mem.mpr ⟨singleton_subset_iff.mpr h,
      (single_size X p).trans_le (h'.trans ht)⟩, by simp [single_size,h']⟩
  · intro p _ q _ he; simpa using he
  · intro S hS
    obtain ⟨h,h₁,h₂⟩ := mem_filter.mp hS
    obtain ⟨p,rfl⟩ := card_eq_one.mp h₁
    rw [single_size] at h₂
    exact ⟨p,mem_filter.mpr ⟨singleton_subset_iff.mp (short_mem.mp h).1,h₂⟩,rfl⟩
  · intro p _; simp [mon]

lemma atom_eval (X : ℕ) (ht : τ ≤ level) (U : Parts) :
    evaluate X (atom X τ) U = dust X τ U := atom_formula X ht U _

lemma atom_mean (z : ℕ) (ht : 0 < τ) (ht' : τ ≤ level) :
    ∀ᶠ X : ℕ in atTop, model z X (atom X τ) ≤ 2*τ := by
  filter_upwards [mass_bound z ht] with X h
  have he := (abs_le.mp (h τ ht.le (ht'.trans (by norm_num [level])))).2
  rw [model,atom_formula X ht']
  exact le_trans (show _ ≤ τ + τ from sub_le_iff_le_add.mp he) (by linarith)

lemma dust_nn (X : ℕ) (τ : ℝ) (U : Parts) : 0 ≤ dust X τ U := size_nn _ _

lemma dust_mono (X : ℕ) (τ : ℝ) (h : U ⊆ P) : dust X τ U ≤ dust X τ P :=
  size_le (filter_subset_filter _ h)

lemma dust_eq (h : U ⊆ pool z X) (τ : ℝ) :
    size X U = size X (U ∩ stock z X τ) + dust X τ U := by
  have he : U ∩ stock z X τ = U.filter (fun p => ¬score X p ≤ τ) := by
    ext p
    simp only [mem_inter,stock_mem,mem_filter, not_le]
    exact ⟨fun hp => ⟨hp.1,hp.2.2⟩,fun hp => ⟨hp.1,h hp.1,hp.2⟩⟩
  rw [he,dust,size,size,size,add_comm, sum_filter_add_sum_filter_not]

lemma omit_tiny (hs : U ⊆ pool z X) (hv : size X U ≤ level)
    (g : MeasureFn) (hg : ∀ T ∈ short X level U, |g T| ≤ C) (hc : 0 ≤ C) (τ : ℝ) :
    evaluate X g U ≤ evaluate X g (U ∩ stock z X τ) + Real.exp 4 * C * dust X τ U := by
  let V := stock z X τ
  let k := fun p => if score X p ≤ τ then (1:ℝ) else 0
  let Q := short X level U
  have hi : (∑ T ∈ Q, mon (score X) T * ∑ p ∈ T, C * k p) =
      ∑ T ∈ Q, mon (score X) T * C * term X (fun p => score X p*k p) level U T :=
    inc_with X (score X) level U (fun _ => C) k
  have he : (∑ T ∈ Q, mon (score X) T * ∑ p ∈ T, C * k p) ≤
      Real.exp 4 * C * dust X τ U := by
    have hm := score_bound (P := U) (X := X) (f := fun _ => C) hc
      (hv.trans (by norm_num [level])) (fun _ _ => le_of_eq (abs_of_nonneg hc))
    rw [hi]
    apply le_trans _ (mul_le_mul_of_nonneg_right hm (dust_nn X τ U))
    rw [sum_mul]
    refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mon_nn (score_nn X) T) hc)
    simp only [term,k,mul_ite,mul_one,mul_zero,← sum_filter]
    exact size_le (filter_subset_filter _ ((filter_subset _ _).trans sdiff_subset))
  have hl : short X level (U ∩ V) = Q.filter (· ⊆ V) := by
    ext S; simp only [Q,mem_filter,short_mem,subset_inter_iff]; tauto
  apply le_trans _ (add_le_add le_rfl he)
  change _ ≤ evaluate X g (U ∩ V) + _
  rw [evaluate,evaluate,hl,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro T ht
  have hnn (p : ℕ) (hp : p ∈ T) : 0 ≤ C * k p := mul_nonneg hc (ite_nonneg zero_le_one le_rfl)
  split
  · exact le_add_of_nonneg_right (mul_nonneg (mon_nn (score_nn X) _) (sum_nonneg hnn))
  next hn =>
    obtain ⟨p,hp,hp'⟩ := not_subset.mp hn
    have hsmall : score X p ≤ τ := le_of_not_gt fun h =>
      hp' (stock_mem.mpr ⟨hs ((short_mem.mp ht).1 hp),h⟩)
    have hb := single_le_sum hnn hp
    simp only [k,ite_eq_left hsmall,mul_one] at hb
    rw [zero_add]
    exact mul_le_mul_of_nonneg_left (((le_abs_self _).trans (hg T ht)).trans hb)
      (mon_nn (score_nn X) _)

end Sift

end Profile

namespace Profile

namespace Sift

structure Safe (z X : ℕ) (N κ B δ K : ℝ) (f : MeasureFn) : Prop where
  bound : ∀ T ∈ short X level (pool z X), |f T| ≤ B
  profit : δ ≤ model z X f
  negative : ∀ U ⊆ pool z X, N-κ ≤ size X U → size X U ≤ N →
    (∀ p ∈ U, score X p ≤ K) → evaluate X f U ≤ 0

theorem extract {N κ B δ K : ℝ} (hb : 0 < B) (hδ : 0 < δ)
    (hN : 7/4 < N) (hN' : N < 9/5) (hk : 0 < κ) (hκ : κ ≤ N - 7/4)
    (h : ∀ z : ℕ, ∀ᶠ X : ℕ in atTop, ∃ f, Safe z X N κ B δ K f) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let A : Strip := ⟨2-N+κ/4,2-N+κ/2,by linarith,by linarith,by linarith⟩
  have hp : 0 < bound B := mul_pos (Real.exp_pos _) hb
  have he := div_pos hδ hp
  suffices ha : ∀ y, ∀ᶠ X : ℕ in atTop, Nonempty (Certificate A K (δ / bound B) y X) from
    ⟨A,by change 2-N+κ/2 < 1/4; linarith only [hN,hκ],_,div_pos (mul_pos he A.limit_pos) (by norm_num), A.positive_density he ha⟩
  intro y
  let z := sfMod y
  filter_upwards [eventually_ge_atTop (5:ℕ), h z, actual_size A z
    (by positivity : 0 < κ/4),pool_total z] with X hx hg hat ht
  obtain ⟨f,hf⟩ := hg
  have hx1 : 1 < X := by omega
  refine ⟨⟨support z X, coefficient X (normalize B f), ?_, normalized_norm hb ht hf.bound,
    ?_, ?_, ?_⟩⟩
  · intro m hm
    obtain ⟨h0,hu,hc⟩ := support_ok (le_refl (sfMod y)) hx1 hm
    exact ⟨h0,hu,hc,coefficient_le (normalized hb hf.bound) hm⟩
  · rw [normalized_mean]
    exact div_le_div_of_nonneg_right hf.profit hp.le
  · intro n hn q hq hd
    obtain ⟨m,heq⟩ := hd
    have hq0 := (A.bounds hx1 hq).1.pos
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at heq; omega
    have hd' : m ∣ n^2+1 := heq.symm ▸ dvd_mul_left _ _
    have hu := value_bound hx (mem_Ioc.mp hn).2
    have hl := (Nat.le_of_dvd (by positivity) hd').trans (hu.1.trans hu.2)
    rw [normalized_sum hq0 hm0 heq,div_le_one hp]
    exact score_bound hb.le (actual_le z hx1 hm0 hl) (fun T hT =>
      hf.bound T (short_mem.mpr ⟨(short_mem.mp hT).1.trans (actual_sub z X m),(short_mem.mp hT).2⟩))
  intro n hn q hq hd hs hsmall
  obtain ⟨m,heq⟩ := hd
  have hq0 := (A.bounds hx1 hq).1.pos
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz,mul_zero] at heq; omega
  rw [normalized_sum hq0 hm0 heq]
  obtain ⟨hl,hu⟩ := hat n hn q hq m heq hs
  dsimp [A] at hl hu
  apply div_nonpos_of_nonpos_of_nonneg _ hp.le
  exact hf.negative _ (actual_sub _ _ _) (by linarith only [hl,hk]) (by linarith only [hu])
    (actual_small hx1 heq hsmall)

end Sift

end Profile

namespace Profile

namespace Sift

variable {z X p : ℕ} {κ τ C B N K η ε L₀ a : ℝ} {U T : Parts} {g w H : MeasureFn}

def covers (X : ℕ) (N K η ε : ℝ) (g H : MeasureFn) :=
  ∀ T : Parts, N-K-η ≤ size X T → size X T ≤ N-level →
    (N - size X T) * evaluate X g T ≤ reward X ε H T

def penalty (κ B : ℝ) := 2 * bound B + bound B / κ

def weighted (X : ℕ) (N κ τ B : ℝ) (g w : MeasureFn) (T : Parts) :=
  adjustedRow X N κ g T - w T - penalty κ B * atom X τ T

lemma remove_large (hp : p ∈ U) (h : level < score X p) :
    short X level U = short X level (U.erase p) := by
  ext T
  rw [short_mem,short_mem]
  refine ⟨fun ⟨hs,ht⟩ => ⟨?_,ht⟩,fun ⟨hs,ht⟩ => ⟨hs.trans (erase_subset _ _),ht⟩⟩
  intro q hq
  apply mem_erase.mpr
  refine ⟨?_,hs hq⟩
  rintro rfl
  have hc : score X q ≤ size X T := single_le_sum (f := score X) (fun _ _ => score_nn X _) hq
  exact h.not_ge (hc.trans ht)

lemma large_bound (g : MeasureFn) (hp : p ∈ U) (hb : level < score X p)
    (hl : N-κ ≤ size X U) (hu : size X U ≤ N) (hn : N ≤ 9/5) :
    evaluate X (adjustedRow X N κ g) U ≤ evaluate X g (U.erase p) * score X p := by
  have he : size X (U.erase p) + score X p = size X U := sum_erase_add _ _ hp
  have hs : size X (U.erase p) ≤ level := by unfold level at *; linarith only [he,hu,hb,hn]
  have hQ : short X level (U.erase p) = (U.erase p).powerset :=
    filter_true_of_mem fun _ ht => (size_le (mem_powerset.mp ht)).trans hs
  have hc : |N - size X U| ≤ κ := by rw [abs_le]; constructor <;> linarith
  rw [evaluate,evaluate,remove_large hp hb,hQ]
  refine le_trans (sum_le_sum fun T _ =>
    mul_le_mul_of_nonneg_left (row_lower g T hc) (mon_nn (score_nn X) T)) ?_
  rw [complete,← he,add_sub_cancel_left]

lemma transfer (hs : U ⊆ pool z X) (hp : p ∈ U) (hb : level < score X p)
    (hl : N-κ ≤ size X U) (hu : size X U ≤ N) (hn : N ≤ 9/5)
    (hh : ∀ T, 0 ≤ H T) (hB : 0 ≤ B)
    (hg : ∀ T ∈ short X level (pool z X), |g T| ≤ B)
    (hc : covers X N K η ε g H) (hK : score X p ≤ K) (hd : dust X τ U ≤ κ)
    (hk : 2*κ ≤ η) (hw : Represents z X (cover X (stock z X τ) ε H) L₀ a w) :
    evaluate X (adjustedRow X N κ g) U ≤
      evaluate X w U + 2 * bound B * dust X τ U := by
  let R := U.erase p
  let T := R ∩ stock z X τ
  have hr : R ⊆ U := erase_subset _ _
  have hR := hr.trans hs
  have he : size X R + score X p = size X U := sum_erase_add _ _ hp
  have hv : size X R ≤ level := by unfold level at *; linarith only [he,hu,hb,hn]
  have hd' := dust_mono X τ hr
  have hsplit : size X R = size X T + dust X τ R := dust_eq hR τ
  have ht : size X T ≤ size X R := size_le inter_subset_left
  have h₁ : N-K-η ≤ size X T := by linarith only [hK,hd,hd',hsplit,hk,he,hl]
  have h₂ : size X T ≤ N-level := by linarith only [ht,hu,he,hb]
  have ht' := cover_ge X (stock z X τ) R ε hh (ht.trans hv)
  have h₃ : evaluate X g T * score X p ≤ evaluate X w U := by
    have hw' : evaluate X w U = cover X (stock z X τ) ε H R := by
      rw [← hw.eq R hR,evaluate,remove_large hp hb]; rfl
    rw [hw']
    rcases le_total 0 (evaluate X g T) with hg'|hg'
    · rw [mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [he,hu,ht]) hg')
        ((hc T h₁ h₂).trans ht')
    exact (mul_nonpos_of_nonpos_of_nonneg hg' (score_nn _ _)).trans (cover_nn _ _ _ _ hh)
  have h₄ := omit_tiny hR hv g (fun S h => hg S (short_mem.mpr
    ⟨(short_mem.mp h).1.trans hR,(short_mem.mp h).2⟩)) hB τ
  apply (large_bound g hp hb hl hu hn).trans
  apply (mul_le_mul_of_nonneg_right h₄ (score_nn X p)).trans
  rw [add_mul]
  apply add_le_add h₃
  have hp' : score X p ≤ 2 := by linarith only [he,hu,hn,size_nn X R]
  have hn' : 0 ≤ bound B := mul_nonneg (Real.exp_pos _).le hB
  have ha := mul_le_mul (mul_le_mul_of_nonneg_left hd' hn') hp' (score_nn X p)
    (mul_nonneg hn' (dust_nn X τ U))
  unfold bound at *
  linarith only [ha]

lemma weighted_eval (X : ℕ) (N κ B : ℝ) (ht : τ ≤ level) (g w : MeasureFn) (U : Parts) :
    evaluate X (weighted X N κ τ B g w) U =
      evaluate X (adjustedRow X N κ g) U - evaluate X w U - penalty κ B * dust X τ U := by
  rw [← atom_eval X ht]
  simp only [evaluate,weighted,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  apply sum_congr rfl; intros; ring

end Sift

end Profile

namespace Profile

namespace Sift

open Columns

variable {z X : ℕ} {κ τ B N K E L a ε η : ℝ} {w g H : MeasureFn}
    {R : Program} {G : Price}

lemma penalty_nn (hk : 0 < κ) (hb : 0 < B) : 0 ≤ penalty κ B := by
  unfold penalty bound; positivity

lemma weighted_model (z X : ℕ) (N κ τ B : ℝ) (g w : MeasureFn) :
    model z X (weighted X N κ τ B g w) =
      model z X (adjustedRow X N κ g) - model z X w - penalty κ B * model z X (atom X τ) := by
  simp only [model,weighted,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

lemma weighted_bound (hk : 0 < κ) (hb : 0 < B)
    (hg : ∀ T ∈ short X level (pool z X), |adjustedRow X N κ g T| ≤ B)
    (hw : ∀ T ∈ short X level (pool z X), |w T| ≤ L) (τ : ℝ) :
    ∀ T ∈ short X level (pool z X), |weighted X N κ τ B g w T| ≤ B+L+penalty κ B := by
  intro T ht
  apply (abs_sub _ _).trans
  refine add_le_add ((abs_sub _ _).trans (add_le_add (hg T ht) (hw T ht))) ?_
  rw [abs_mul, abs_of_nonneg (penalty_nn hk hb)]
  exact mul_le_of_le_one_right (penalty_nn hk hb) (atom_bd _ _ _)

lemma nonpositive (h : Extension N level E R G)
    (hk : 0 < κ) (hk' : κ ≤ E) (hk'' : 2*κ ≤ η) (ht : τ ≤ level)
    (hb : 0 < B)
    (hg : ∀ T ∈ short X level (pool z X), |G (score X) T| ≤ B)
    (hg' : ∀ T ∈ short X level (pool z X), |adjustedRow X N κ (G (score X)) T| ≤ B)
    (hh : ∀ T, 0 ≤ H T)
    (hc : covers X N K η ε (G (score X)) H)
    (hw : Represents z X (cover X (stock z X τ) ε H) L a w) :
    ∀ U ⊆ pool z X, N-κ ≤ size X U → size X U ≤ N →
    (∀ p ∈ U, score X p ≤ K) →
      evaluate X (weighted X N κ τ B (G (score X)) w) U ≤ 0 := by
  intro U hs hl hu hsm
  have hw' := (hw.eq U hs).symm ▸ cover_nn X (stock z X τ) U ε hh
  have hb' : 0 < bound B := mul_pos (Real.exp_pos _) hb
  have h0 : 0 ≤ penalty κ B * dust X τ U := mul_nonneg (penalty_nn hk hb) (dust_nn _ _ _)
  rw [weighted_eval X N κ B ht]
  rcases le_total (dust X τ U) κ with hd|hd
  · by_cases hall : ∀ p ∈ U, score X p ≤ level
    · refine sub_nonpos.mpr ((sub_le_self _ hw').trans (le_trans ?_ h0))
      exact complete_ineq _ (by rw [abs_le]; constructor <;> linarith) fun T hT ht' =>
        h.stable (by linarith) hu X T ht' (size_le hT) fun p hp => hall p (hT hp)
    push Not at hall
    obtain ⟨p,hp,hb''⟩ := hall
    rw [sub_nonpos,sub_le_iff_le_add']
    exact (transfer hs hp hb'' hl hu h.upper.le hh hb.le hg hc (hsm p hp) hd hk'' hw).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (div_nonneg hb'.le hk.le)) (dust_nn _ _ _)))
  have hu' : size X U ≤ 3 := by linarith only [hu,h.upper]
  have hs' : evaluate X (adjustedRow X N κ (G (score X))) U ≤ bound B :=
    score_bound hb.le hu' (fun T hT =>
      hg' T (short_mem.mpr ⟨(short_mem.mp hT).1.trans hs,(short_mem.mp hT).2⟩))
  have ht' : bound B ≤ penalty κ B * dust X τ U :=
    (div_le_iff₀ hk).mp (le_add_of_nonneg_left (by positivity : 0 ≤ 2 * bound B)) |>.trans
      (mul_le_mul_of_nonneg_left hd (penalty_nn hk hb))
  exact sub_nonpos.mpr ((sub_le_self _ hw').trans (hs'.trans ht'))

lemma ext_bound (h : Extension N level E R G) (z X : ℕ) :
    ∀ T ∈ short X level (pool z X), |G (score X) T| ≤ envelope R := by
  intro T ht
  have hs := (short_mem.mp ht).2
  rw [h.short_eq hs]
  have hf := fit_bound R (le_refl 0) hs
  simp only [fit,zero_mul,sub_zero,add_zero] at hf
  have hw := weight_pos R
  unfold envelope
  linarith only [hw,hf,show 0 ≤ (width R:ℝ)*weight R by positivity]

lemma ext_cost (h : Extension N level E R G) (z X : ℕ) (hk : 0 < κ) (hk' : κ ≤ 1) :
    ∀ T ∈ short X level (pool z X), |adjustedRow X N κ (G (score X)) T| ≤ envelope R := by
  intro T ht
  have hs := (short_mem.mp ht).2
  rw [h.adjusted_eq _ _ hs]
  exact fit_cost R h.lower.le h.upper hk.le hk' le_rfl zero_le_one hs

end Sift

end Profile

namespace Profile

namespace Sift

open Columns

variable {z X : ℕ} {κ τ B N K E v a ε η δ : ℝ} {w g H : MeasureFn}
    {R : Program} {G : Price}

lemma ext_income (h : Extension N level E R G) (z : ℕ) (hk : 0 < κ)
    (hδ : 0 < δ) (hsmall : κ * bound (envelope R) ≤ δ) :
    ∀ᶠ X : ℕ in atTop, gain R * (N-level) - 3*δ ≤
      model z X (adjustedRow X N κ (G (score X))) := by
  have hlim := (eval_average z R).eventually
    (lt_mem_nhds (show gain R - δ < gain R by linarith))
  filter_upwards [hlim,mean_identity z (envelope_pos R) hδ,pool_total z] with X hm hi ht
  have hg := ext_bound h z X
  have he := (abs_le.mp (hi N _ hg)).1
  have hr := model_bound (envelope_pos R).le ht hg
  simp_rw [abs_mul,abs_of_nonneg (mon_nn (wt_nn X) _)] at hr
  let g := G (score X)
  have hA : model z X g = model z X (eval (score X) R) := by
    exact sum_congr rfl fun T hT => congrArg (_ * ·) (h.short_eq (short_mem.mp hT).2)
  have hid : model z X (adjustedRow X N κ g) = model z X (row X N g) -
      κ * ∑ T ∈ short X level (pool z X), mon (wt X) T * |g T| := by
    simp only [model, adjustedRow, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  change gain R - δ < model z X (eval (score X) R) at hm
  rw [← hA] at hm
  have hn : 0 ≤ N-level := by unfold level; linarith only [h.lower]
  have hv : N-level ≤ 1 := by unfold level; linarith only [h.upper]
  unfold g at *
  unfold bound at hsmall
  linarith only [hid,he,hsmall,mul_le_mul_of_nonneg_left hr hk.le,
    mul_le_mul_of_nonneg_right hm.le hn, mul_le_mul_of_nonneg_left hv hδ.le]

structure Plan (N K ε η C v : ℝ) (G : Price) (H : Price) : Prop where
  precision : 0 < ε
  small : ε ≤ 1
  buffer : 0 < η
  nn : ∀ x T, 0 ≤ H x T
  cap : ∀ x T, H x T ≤ C
  shields : ∀ X : ℕ, covers X N K η ε (G (score X)) (H (score X))
  budget : ∀ z : ℕ, ∀ τ : ℝ, 0 < τ → τ ≤ ε → 18*τ ≤ (ε/2)^6 →
    ∀ᶠ X : ℕ in atTop, expense X (stock z X τ) (H (score X)) ≤ v * Z X (stock z X τ) 1

lemma Plan.payment_bound {H : Price} (p : Plan N K ε η B v G H)
    (z : ℕ) (ht : 0 < τ) (ht' : τ ≤ ε) (hs : 18*τ ≤ (ε/2)^6) :
    ∀ᶠ X : ℕ in atTop, payment X (stock z X τ) ε (H (score X)) ≤ v := by
  filter_upwards [p.budget z τ ht ht' hs,
    adequate_stock z ht (ht'.trans p.small) p.precision p.small hs] with X he ha
  apply le_of_mul_le_mul_right _ (Z_pos X (stock z X τ) zero_le_one)
  exact (payment_le (fun q hq => (pool_mem.mp (stock_sub hq)).1) ha (p.nn _)).trans he

theorem Plan.density {H : Price} (p : Plan N K ε η B v G H)
    (h : Extension N level E R G) (hp : v < gain R * (N-level)) :
    ∃ A : Strip, A.b < 1/4 ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop, e * X ≤ ((A.candidates K X).card : ℝ) := by
  let d := (gain R * (N-level) - v) / 5
  have hd : 0 < d := div_pos (sub_pos.mpr hp) (by norm_num)
  have hb := envelope_pos R
  have hbp := mul_pos (Real.exp_pos 4) hb
  let k := min (min 1 (N-7/4)) (min (min E (η/2)) (d / bound (envelope R)))
  have hk : 0 < k := lt_min (lt_min zero_lt_one (sub_pos.mpr h.lower))
    (lt_min (lt_min h.room (half_pos p.buffer)) (div_pos hd hbp))
  have hk' : k ≤ min (min 1 (N-7/4)) (min (min E (η/2)) (d / bound (envelope R))) := le_rfl
  simp only [le_min_iff] at hk'
  obtain ⟨⟨hk₁,hk₂⟩,⟨hk₃,hk₄⟩,hk₅⟩ := hk'
  have hcost := (le_div_iff₀ (show 0 < bound (envelope R) from hbp)).mp hk₅
  let L := penalty k (envelope R)
  have hL : 0 < L := by unfold L penalty bound; positivity
  let t := min (min level ε) (min ((ε/2)^6/18) (d / (2*L)))
  have he := p.precision
  have ht : 0 < t := by unfold t level; positivity
  have ht' : t ≤ min (min level ε) (min ((ε/2)^6/18) (d / (2*L))) := le_rfl
  simp only [le_min_iff] at ht'
  obtain ⟨⟨ht₁,ht₂⟩,ht₃,ht₄⟩ := ht'
  have hs : 18*t ≤ (ε/2)^6 := by linarith only [ht₃]
  have hloss : L * (2*t) ≤ d := by linarith only [(le_div_iff₀ (by positivity : 0 < 2*L)).mp ht₄]
  obtain ⟨m,hm⟩ := exists_nat_ge (1/t)
  have hB := (p.nn (fun _ => 0) ∅).trans (p.cap _ _)
  let C := coeffLimit (coverLimit B (Real.exp 4 / t) m) t m
  have hC : 0 ≤ C := by unfold C coeffLimit coverLimit; positivity
  apply extract (B := envelope R + C + L) (by positivity) hd h.lower h.upper hk hk₂
  intro z
  filter_upwards [ext_income h z hk hd hcost, p.payment_bound z ht ht₂ hs, atom_mean z ht ht₁,
    cover_represents z ht (ht₂.trans p.small) he.le hB hm] with X hi hu ha hr
  obtain ⟨w,hw⟩ := hr _ (p.nn (score X)) (p.cap (score X))
  have hg := ext_bound h z X
  have hg' := ext_cost h z X hk hk₁
  refine ⟨weighted X N k t (envelope R) (G (score X)) w, weighted_bound hk hb hg' hw.bounded t,
    ?_,nonpositive h hk hk₃ (by linarith only [hk₄]) ht₁ hb hg hg' (p.nn _) (p.shields X) hw⟩
  rw [weighted_model,hw.mass]
  have hα := (mul_le_mul_of_nonneg_left ha hL.le).trans hloss
  unfold L d at *
  linarith only [hi,hu,hα]

end Sift

end Profile

namespace Profile

namespace Sift

variable {X z : ℕ} {P T : Parts} {l h ε τ : ℝ}

def before (X : ℕ) (P : Parts) (v : ℝ) := P.powerset.filter (fun U => size X U < v)
def line (X : ℕ) (P : Parts) (l h : ℝ) :=
  P.powerset.filter (fun U => l ≤ size X U ∧ size X U < h)
def totalD (S : Finset Parts) := ∑ U ∈ S, mon dens U

lemma line_mem {U : Parts} :
    U ∈ line X P l h ↔ U ⊆ P ∧ l ≤ size X U ∧ size X U < h := by
  simp only [line,mem_filter,mem_powerset]

lemma before_sub (X : ℕ) (P : Parts) (v : ℝ) : before X P v ⊆ short X v P :=
  fun _ h => short_mem.mpr ⟨mem_powerset.mp (mem_filter.mp h).1,(mem_filter.mp h).2.le⟩

lemma totalD_mono {S T : Finset Parts} (h : S ⊆ T) : totalD S ≤ totalD T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => mon_nn dens_nn _

lemma totalD_nn (S : Finset Parts) : 0 ≤ totalD S :=
  sum_nonneg fun _ _ => mon_nn dens_nn _

lemma line_mass (X : ℕ) (P : Parts) (hl : l ≤ h) :
    totalD (line X P l h) = totalD (before X P h) - totalD (before X P l) := by
  have hl' : before X P l ⊆ before X P h := by
    intro U hu
    obtain ⟨ha,hb⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨ha, hb.trans_le hl⟩
  have he : line X P l h = before X P h \ before X P l := by
    ext U; simp only [line,before,mem_filter,Finset.mem_sdiff,← not_lt]; tauto
  rw [he,eq_sub_iff_add_eq]; exact sum_sdiff hl'

lemma before_lo (ha : adequate X P ε) (he : 0 < ε) (hs : T ⊆ P) (ht : size X T ≤ 1)
    (v : ℝ) (hv : v ≤ 1) :
    (v-3*ε) * Z X P 1 ≤ totalD (before X (P \ T) v) := by
  rcases le_total ε v with h|h
  · have h₀ := sub_nonneg.mpr h
    have h₁ := (sub_le_self v he.le).trans hv
    have hh := (ha _ hs ht _ h₀ h₁).1
    rw [show v-3*ε = v-ε-2*ε by ring]
    apply hh.trans
    apply totalD_mono
    intro U hu
    obtain ⟨hu,hv'⟩ := short_mem.mp hu
    exact mem_filter.mpr ⟨mem_powerset.mpr hu,by linarith only [he,hv']⟩
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Z_nn _ _ _)).trans (totalD_nn _)

lemma before_hi (ha : adequate X P ε) (_he : 0 < ε) (hs : T ⊆ P) (ht : size X T ≤ 1)
    (v : ℝ) (hv : v ≤ 1) :
    totalD (before X (P \ T) v) ≤ (max 0 v+ε) * Z X P 1 := by
  apply le_trans _ (ha _ hs ht _ (le_max_left _ _) (max_le zero_le_one hv)).2
  exact (totalD_mono (before_sub X (P \ T) v)).trans (Z_mono (subset_refl _) (le_max_right _ _))

lemma line_hi (ha : adequate X P ε) (he : 0 < ε) (hs : T ⊆ P) (ht : size X T ≤ 1)
    (hl : l ≤ h) (hh : h ≤ 1) :
    totalD (line X (P \ T) l h) ≤ (h-l+4*ε) * Z X P 1 := by
  have hz := Z_nn X P 1
  rw [line_mass X _ hl]
  have h₁ := before_hi ha he hs ht h hh
  rcases le_total 0 h with hn|hn
  · rw [max_eq_right hn] at h₁
    linarith only [h₁,before_lo ha he hs ht l (hl.trans hh)]
  rw [max_eq_left hn] at h₁
  have hb : ε ≤ h-l+4*ε := by linarith
  linarith only [mul_le_mul_of_nonneg_right hb hz,h₁,totalD_nn (before X (P \ T) l)]

lemma line_lo (ha : adequate X P ε) (he : 0 < ε) (hs : T ⊆ P) (ht : size X T ≤ 1)
    (hl : l ≤ h) (hh : h ≤ 1) (hn : 0 ≤ l) :
    (h-l-4*ε) * Z X P 1 ≤ totalD (line X (P \ T) l h) := by
  rw [line_mass X _ hl]
  have h₁ := before_hi ha he hs ht l (hl.trans hh)
  rw [max_eq_right hn] at h₁
  linarith only [h₁,before_lo ha he hs ht h hh]

lemma line_base (ha : adequate X P ε) (he : 0 < ε) (hl : l ≤ h) (hh : h ≤ 1) :
    totalD (line X P l h) ≤ (h-l+4*ε) * Z X P 1 := by
  simpa using line_hi ha he (empty_subset P) (by norm_num [size]) hl hh

lemma line_point (X : ℕ) (l h : ℝ) {p : ℕ} (hp : p ∈ P) :
    (∑ T ∈ line X P l h, if p ∈ T then mon dens T else 0) =
      dens p * totalD (line X (P.erase p) (l - score X p) (h - score X p)) := by
  rw [← sum_filter,totalD,mul_sum]
  apply sum_nbij' (fun S => S.erase p) (insert p)
  · intro S hs
    obtain ⟨ht,hp'⟩ := mem_filter.mp hs
    obtain ⟨ha,hb,hc⟩ := line_mem.mp ht
    have he : size X (S.erase p) + score X p = size X S := sum_erase_add _ _ hp'
    exact line_mem.mpr ⟨erase_subset_erase _ ha,by linarith,by linarith⟩
  · intro S hs
    obtain ⟨ha,hb,hc⟩ := line_mem.mp hs
    have hn : p ∉ S := fun h => notMem_erase p P (ha h)
    have he : size X (insert p S) = score X p + size X S := sum_insert hn
    exact mem_filter.mpr ⟨line_mem.mpr ⟨insert_subset hp (ha.trans (erase_subset _ _)),
      by linarith,by linarith⟩,mem_insert_self _ _⟩
  · intro S hs; exact insert_erase (mem_filter.mp hs).2
  · intro S hs; exact erase_insert (fun h => notMem_erase p P ((line_mem.mp hs).1 h))
  · intro S hs; exact (mul_prod_erase _ dens (mem_filter.mp hs).2).symm

end Sift

end Profile

namespace Profile

namespace Sift

variable {X z : ℕ} {P T : Parts} {l h a b ε τ : ℝ}

def gate (X : ℕ) (P : Parts) (a b : ℝ) := P.filter (fun p => a ≤ score X p ∧ score X p < b)
def area (X : ℕ) (P : Parts) (l h a b : ℝ) :=
  ∑ T ∈ line X P l h, ((gate X T a b).card:ℝ) * mon dens T

lemma gate_mem {p : ℕ} : p ∈ gate X P a b ↔ p ∈ P ∧ a ≤ score X p ∧ score X p < b :=
  mem_filter

lemma area_sum (X : ℕ) (P : Parts) (l h a b : ℝ) :
    area X P l h a b =
      ∑ p ∈ gate X P a b, dens p * totalD (line X (P.erase p) (l-score X p) (h-score X p)) := by
  have he : ∀ T ∈ line X P l h, gate X T a b = (gate X P a b).filter (· ∈ T) := by
    intro T ht
    ext p; simp only [gate_mem,mem_filter]
    have : p ∈ T → p ∈ P := fun hp => (line_mem.mp ht).1 hp
    tauto
  simp_rw [area]
  rw [sum_congr rfl (fun T ht => congrArg (fun V : Parts => (V.card:ℝ)*mon dens T) (he T ht))]
  have hi (T : Parts) : (((gate X P a b).filter (· ∈ T)).card:ℝ)*mon dens T =
      ∑ p ∈ gate X P a b, if p ∈ T then mon dens T else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp only [hi]
  rw [sum_comm]
  exact sum_congr rfl fun p hp => line_point X l h (gate_mem.mp hp).1

lemma area_nn (X : ℕ) (P : Parts) (l h a b : ℝ) : 0 ≤ area X P l h a b :=
  sum_nonneg fun T _ => mul_nonneg (by positivity) (mon_nn dens_nn T)

lemma area_zero (X : ℕ) (P : Parts) (l b : ℝ) (ha : h ≤ a) : area X P l h a b = 0 := by
  apply sum_eq_zero
  intro T ht
  have he : gate X T a b = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨h₀,h₁,_⟩ := gate_mem.mp hp
    have hs : score X p ≤ size X T := single_le_sum (f := score X) (fun _ _ => score_nn X _) h₀
    linarith only [hs,ha,h₁,(line_mem.mp ht).2.2]
  simp [he]

def spaced (X : ℕ) (P : Parts) (ε r : ℝ) :=
  ∀ a b : ℝ, r ≤ a → a ≤ b → b ≤ 1 →
    b-a-3*ε ≤ b * ∑ p ∈ gate X P a b, dens p ∧
    a * ∑ p ∈ gate X P a b, dens p ≤ b-a+3*ε

lemma spaced_stock (z : ℕ) (he : 0 < ε) {r : ℝ} (hr : ε < r) (ht : τ ≤ ε) :
    ∀ᶠ X : ℕ in atTop, spaced X (stock z X τ) ε r := by
  filter_upwards [mass_bound z he] with X h
  intro a b ha hab hb
  let G := gate X (stock z X τ) a b
  have h₁ : band z X (b-ε) ⊆ band z X a ∪ G := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    rcases le_or_gt (score X p) a with h'|h'
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h'⟩)
    exact mem_union_right _ (gate_mem.mpr ⟨stock_mem.mpr ⟨hp,by linarith⟩,h'.le,by linarith⟩)
  have h₂ : band z X (a-ε) ∪ G ⊆ band z X b := by
    intro p hp
    rcases mem_union.mp hp with h'|h'
    · obtain ⟨hp,hq⟩ := mem_filter.mp h'
      exact mem_filter.mpr ⟨hp,by linarith⟩
    obtain ⟨hp,_,hq⟩ := gate_mem.mp h'
    exact mem_filter.mpr ⟨stock_sub hp,hq.le⟩
  have hd : Disjoint (band z X (a-ε)) G := by
    refine disjoint_left.mpr fun p hp hq => ?_
    linarith only [(mem_filter.mp hp).2,(gate_mem.mp hq).2.1,he]
  have hs₁ := (sum_le_sum_of_subset_of_nonneg h₁ (fun p _ _ => wt_nn X p)).trans
    (union_le X (band z X a) G)
  have hs₂ := sum_le_sum_of_subset_of_nonneg h₂ (fun p _ _ => wt_nn X p)
  rw [sum_union hd] at hs₂
  have ha' := (abs_le.mp (h a (by linarith) (by linarith))).2
  have hb' := (abs_le.mp (h b (by linarith) hb)).2
  have ha'' := (abs_le.mp (h (a-ε) (by linarith) (by linarith))).1
  have hb'' := (abs_le.mp (h (b-ε) (by linarith) (by linarith))).1
  unfold mass at ha' hb' ha'' hb''
  constructor
  · rw [mul_sum]
    have hu : ∑ p ∈ G, wt X p ≤ ∑ p ∈ G, b * dens p := sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_right (gate_mem.mp hp).2.2.le (dens_nn _)
    linarith only [hu,hs₁,ha',hb'']
  rw [mul_sum]
  have hl : ∑ p ∈ G, a * dens p ≤ ∑ p ∈ G, wt X p := sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_right (gate_mem.mp hp).2.1 (dens_nn _)
  linarith only [hl,hs₂,hb',ha'']

end Sift

end Profile

namespace Profile

namespace Sift

variable {X z : ℕ} {P T : Parts} {l h a b r ε τ : ℝ}

lemma area_hi (ha : adequate X P ε) (he : 0 < ε) (hg : spaced X P ε r)
    (hl : l ≤ h) (hh : h ≤ 1) (hr : r ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hp : 0 ≤ a) :
    a * area X P l h a b ≤ (b-a+3*ε) * ((h-l+4*ε) * Z X P 1) := by
  have hn : 0 ≤ (h-l+4*ε) * Z X P 1 := mul_nonneg (by linarith) (Z_nn _ _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (hg _ _ hr hab hb).2 hn)
  rw [area_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [sum_mul]
  apply sum_le_sum
  intro p hm
  obtain ⟨hP,_,hpu⟩ := gate_mem.mp hm
  apply mul_le_mul_of_nonneg_left _ (dens_nn _)
  have hn' : size X {p} ≤ 1 := (single_size X p).trans_le (hpu.le.trans hb)
  have hi := line_hi ha he (singleton_subset_iff.mpr hP) hn'
    (sub_le_sub_right hl (score X p)) ((sub_le_self _ (score_nn X p)).trans hh)
  rwa [sdiff_singleton_eq_erase,sub_sub_sub_cancel_right] at hi

lemma area_lo (ha : adequate X P ε) (he : 0 < ε) (hg : spaced X P ε r)
    (hl : l ≤ h) (hh : h ≤ 1) (hr : r ≤ a) (hab : a ≤ b) (hb : b ≤ l) (hp : 0 ≤ b)
    (hl' : 0 ≤ h-l-4*ε) :
    (b-a-3*ε) * ((h-l-4*ε) * Z X P 1) ≤ b * area X P l h a b := by
  have hb' := hb.trans (hl.trans hh)
  have hn : 0 ≤ (h-l-4*ε) * Z X P 1 := mul_nonneg hl' (Z_nn _ _ _)
  apply le_trans (mul_le_mul_of_nonneg_right (hg _ _ hr hab hb').1 hn)
  rw [area_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [sum_mul]
  apply sum_le_sum
  intro p hm
  obtain ⟨hP,_,hpu⟩ := gate_mem.mp hm
  apply mul_le_mul_of_nonneg_left _ (dens_nn _)
  have hn' : size X {p} ≤ 1 := (single_size X p).trans_le (hpu.le.trans hb')
  have hi := line_lo ha he (singleton_subset_iff.mpr hP) hn'
    (sub_le_sub_right hl (score X p)) ((sub_le_self _ (score_nn X p)).trans hh)
    (sub_nonneg.mpr (hpu.le.trans hb))
  rwa [sdiff_singleton_eq_erase,sub_sub_sub_cancel_right] at hi

end Sift

end Profile

end Conjectures.QuadraticPrimes.MarkedCofactor

end
