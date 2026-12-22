import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev

/-
SPDX-License-Identifier: Apache-2.0

Pass from Pouly's product law on doubling intervals to averages over all
positive integers up to X, using the one-form and three-form estimates at
the same scales. For the squared-log moment the small primes contribute
at most the ratio of the cutoff logarithm to log X. Summation by parts
in the first Mertens estimate then gives the limiting mean.
-/

open Finset Filter Topology Real MeasureTheory
open scoped Classical
noncomputable section
namespace PrimeMomentsCenter

def avg (f : ℕ → ℝ) (X : ℝ) := (∑ n ∈ Ioc 0 ⌊X⌋₊, f n) / X
def slice (f : ℕ → ℝ) (X : ℝ) := (∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, f n) / X
def triple (f g h : ℕ → ℝ) (n : ℕ) := f n * g (n-1) * h (n-2)
def gap (f g h : ℕ → ℝ) (X : ℝ) :=
  avg (triple f g h) X - avg f X * avg g X * avg h X
def Disk (f : ℕ → ℝ) := ∀ n, |f n| ≤ 1
def unitOn (f : ℕ → ℝ) (X : ℝ) := ∀ n ∈ Ioc 0 ⌊X⌋₊, |f n| ≤ 1

lemma mul_unit {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 :=
  (abs_mul x y).trans_le ((mul_le_of_le_one_right (abs_nonneg _) hy).trans hx)

lemma avg_bound {f : ℕ → ℝ} {X : ℝ} (hx : 0 < X) (hf : unitOn f X) :
    |avg f X| ≤ 1 := by
  rw [avg, abs_div, abs_of_pos hx, div_le_one hx]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
  simpa [Nat.card_Ioc] using Nat.floor_le hx.le

lemma gap_bound {f g h : ℕ → ℝ} {X : ℝ} (hx : 0 < X)
    (hf : Disk f) (hg : Disk g) (hh : Disk h) : |gap f g h X| ≤ 2 := by
  have ht : Disk (triple f g h) := fun n => mul_unit (mul_unit (hf n) (hg _)) (hh _)
  have hm {u : ℕ → ℝ} (hu : Disk u) : |avg u X| ≤ 1 := avg_bound hx (fun n _ => hu n)
  exact (abs_sub _ _).trans ((add_le_add (hm ht)
    (mul_unit (mul_unit (hm hf) (hm hg)) (hm hh))).trans_eq (by norm_num))

lemma product_error {a b c d e f : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (he : |e| ≤ 1) (hf : |f| ≤ 1) :
    |a*b*c - d*e*f| ≤ |a-d| + |b-e| + |c-f| := by
  have h₁ : |(a-d)*(e*f)| ≤ |a-d| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (mul_unit he hf)
  have h₂ : |(b-e)*(a*f)| ≤ |b-e| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (mul_unit ha hf)
  have h₃ : |(c-f)*(a*b)| ≤ |c-f| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (mul_unit ha hb)
  rw [show a*b*c-d*e*f = (a-d)*(e*f)+(b-e)*(a*f)+(c-f)*(a*b) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)

lemma avg_double (f : ℕ → ℝ) {X : ℝ} (hx : 0 < X) :
    avg f (2*X) = (avg f X + slice f X)/2 := by
  rw [avg, avg, slice, ← sum_Ioc_consecutive f (Nat.zero_le _)
    (Nat.floor_mono (show X ≤ 2*X by linarith)), ← add_div, div_div, mul_comm X]

lemma one_error {δ X : ℝ} (hx : 0 < X) {f : ℕ → ℝ} (he : |slice f X - avg f X| ≤ δ) :
    |avg f (2*X) - avg f X| ≤ δ/2 := by
  rw [avg_double f hx, abs_le]
  rw [abs_le] at he
  constructor <;> linarith

lemma gap_double {f g h : ℕ → ℝ} {X δ : ℝ} (hx : 0 < X)
    (hf : Disk f) (hg : Disk g) (hh : Disk h)
    (ef : |slice f X - avg f X| ≤ δ) (eg : |slice g X - avg g X| ≤ δ)
    (eh : |slice h X - avg h X| ≤ δ)
    (et : |slice (triple f g h) X - avg f X * avg g X * avg h X| ≤ δ) :
    |gap f g h (2*X)| ≤ |gap f g h X| / 2 + 2 * δ := by
  have hb {u : ℕ → ℝ} (hu : Disk u) {Y : ℝ} (hy : 0 < Y) :
      |avg u Y| ≤ 1 := avg_bound hy (fun n _ => hu n)
  have hp := (product_error (hb hf (by positivity : 0 < 2*X)) (hb hg (by positivity))
    (hb hg hx) (hb hh hx)).trans
    (add_le_add (add_le_add (one_error hx ef) (one_error hx eg)) (one_error hx eh))
  have hu := abs_le.mp (le_of_eq (rfl : |gap f g h X| = _))
  generalize |gap f g h X| = u at hu ⊢
  rw [gap, avg_double _ hx, abs_le]
  unfold gap at hu
  rw [abs_le] at et hp
  constructor <;> linarith

open ShiftAffine

def readAt (y : ℝ) (u : ℕ → ℝ) (n : ℕ) :=
  if n = 0 then 0 else u (rough y n)

lemma read_bound (y : ℝ) {u : ℕ → ℝ} (hu : Disk u) : Disk (readAt y u) := by
  intro n
  unfold readAt
  split
  · simp
  · exact hu _

def obs {u : ℕ → ℝ} (hu : Disk u) : Observation where
  test d _ := u d
  bound d _ _ := by simpa using hu d

lemma read_val {u : ℕ → ℝ} (hu : Disk u) (y : ℝ) (n : ℕ) :
    (obs hu).value y n = (readAt y u n : ℂ) := by
  by_cases hn : n = 0 <;> simp [Observation.value, positivePart, readAt, obs, hn]

lemma read_mean {u : ℕ → ℝ} (hu : Disk u) (X y : ℝ) :
    (obs hu).mean X y = (avg (readAt y u) X : ℂ) := by
  have h : (∑ n ∈ Ioc 0 ⌊X⌋₊, ∑ b, (obs hu).test (rough y n) b) =
      (2:ℂ) * ∑ n ∈ Ioc 0 ⌊X⌋₊, (readAt y u n : ℂ) := by
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    simp [obs, readAt, (mem_Ioc.mp hn).1.ne', two_mul]
  rw [Observation.mean, h, avg]
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)]

lemma interval {X : ℝ} (hx : 0 < X) :
    IntervalPoints X (2*X) (Ioc ⌊X⌋₊ ⌊2*X⌋₊) := by
  simpa [TripleDensity.band] using TripleDensity.band_interval (show 0 < 2*X by positivity)

def threshold (X : ℝ) := exp (sqrt (log X))

lemma one_slice {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ X y : ℝ, 0 < X → Y ≤ X → Y ≤ y → y ≤ X →
      ∀ u : ℕ → ℝ, Disk u → |slice (readAt y u) X - avg (readAt y u) X| ≤ δ := by
  have hf : Forms (k:=1) (fun _ => 1) (fun _ => 0) :=
    ⟨by decide, fun _ => Nat.zero_lt_one, Function.injective_of_subsingleton _⟩
  filter_upwards [separate_observations LFunction_ne_zero_of_half_lt_re hf
      (by decide : 0 < 1) (by norm_num : (0:ℝ) < 1/2) (by norm_num) hd]
    with Y H X y hx hy hz hu u hdisk
  have hs := H 0 X hy (fun _ => y) hz (fun i h => (h (Subsingleton.elim i 0)).elim)
    (fun _ => hu) (fun _ => obs hdisk) _ TripleDensity.constant_weight X (2*X)
    le_rfl (by linarith) le_rfl _ (interval hx)
  rw [show 2*X-X = X by ring, div_self (Complex.ofReal_ne_zero.mpr hx.ne')] at hs
  have hi : joint (k:=1) (fun _ => 1) (fun _ => 0)
      (fun _ => (obs hdisk).value y) (fun _ => 1) (Ioc ⌊X⌋₊ ⌊2*X⌋₊) =
      ((∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊, readAt y u n : ℝ) : ℂ) := by
    simp [joint,lin,read_val]
  rw [hi, read_mean] at hs
  have hc : cycle 1 (fun _ => 1) = 1 := by simp [cycle]
  rw [hc,one_mul,one_mul,prod_const,card_univ,Fintype.card_fin,pow_one,
    ← Complex.ofReal_div,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hs
  exact hs

lemma three_slice {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ X y : ℝ, 0 < X → Y ≤ X → Y ≤ y → threshold X ≤ y → y ≤ X →
      ∀ u v w : ℕ → ℝ, Disk u → Disk v → Disk w →
        |slice (triple (readAt y u) (readAt y v) (readAt y w)) X -
          avg (readAt y u) X * avg (readAt y v) X * avg (readAt y w) X| ≤ δ := by
  filter_upwards [separate_observations LFunction_ne_zero_of_half_lt_re
      TripleDensity.affine_forms (by decide : 0 < 1) (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) hd] with Y H X y hx hy hz hr hu u v w hf hg hh
  let A : Fin 3 → Observation := ![obs hf,obs hg,obs hh]
  have hs := H 0 X hy (fun _ => y) hz (fun _ _ => by rwa [← sqrt_eq_rpow])
    (fun _ => hu) A _ TripleDensity.constant_weight X (2*X)
    le_rfl (by linarith) le_rfl _ (interval hx)
  rw [show 2*X-X = X by ring, div_self (Complex.ofReal_ne_zero.mpr hx.ne')] at hs
  have hi : joint TripleDensity.slopes TripleDensity.shifts
      (fun i => (A i).value y) (fun _ => 1) (Ioc ⌊X⌋₊ ⌊2*X⌋₊) =
      ((∑ n ∈ Ioc ⌊X⌋₊ ⌊2*X⌋₊,
        triple (readAt y u) (readAt y v) (readAt y w) n : ℝ) : ℂ) := by
    rw [joint,Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [TripleDensity.affine_value, one_mul, Fin.prod_univ_three]
    change (obs hf).value y n * (obs hg).value y (n-1) * (obs hh).value y (n-2) = _
    rw [read_val,read_val,read_val,triple,Complex.ofReal_mul,Complex.ofReal_mul]
  have hc : cycle 1 (fun _ => 1) = 1 := by simp [cycle]
  have hm : (∏ i, (A i).mean X y) =
      ((avg (readAt y u) X * avg (readAt y v) X * avg (readAt y w) X : ℝ) : ℂ) := by
    rw [Fin.prod_univ_three]
    change (obs hf).mean X y * (obs hg).mean X y * (obs hh).mean X y = _
    rw [read_mean,read_mean,read_mean,Complex.ofReal_mul,Complex.ofReal_mul]
  rw [hi,hc,one_mul,one_mul,hm,← Complex.ofReal_div,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at hs
  exact hs

lemma threshold_large : Tendsto threshold atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp tendsto_log_atTop)

lemma threshold_small (k : ℕ) :
    ∀ᶠ X : ℝ in atTop, 2^k * threshold X ≤ X := by
  filter_upwards [tendsto_sqrt_atTop.eventually_ge_atTop ((2:ℝ)^k),
    tendsto_log_atTop.eventually_ge_atTop 4, eventually_gt_atTop (0:ℝ)] with X h h₁ hx
  have hs : threshold X ≤ √X := by
    have hp : √(log X) ≤ log X/2 := by rw [sqrt_le_iff]; constructor <;> nlinarith
    apply le_sqrt_of_sq_le
    rw [threshold, sq, ← exp_add]
    exact (exp_le_exp.mpr (show √(log X) + √(log X) ≤ log X by linarith)).trans_eq (exp_log hx)
  exact (mul_le_mul h hs (exp_pos _).le (sqrt_nonneg X)).trans_eq (mul_self_sqrt hx.le)

/-- The averaging error contracts when two consecutive halves are combined. -/
theorem full_product {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ u v w : ℕ → ℝ, Disk u → Disk v → Disk w →
      |gap (readAt (threshold X) u) (readAt (threshold X) v) (readAt (threshold X) w) X| < ε := by
  let δ := ε/8
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,ho,ht⟩ := ((one_slice hd).and (three_slice hd)).exists
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const 2
  rw [zero_mul] at hp
  obtain ⟨k,hk⟩ := (hp.eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [threshold_large.eventually_ge_atTop Y,threshold_small k] with X hy hx u v w hu hv hw
  let y := threshold X
  have hy₀ : 0 < y := exp_pos _
  have hf := read_bound y hu
  have hg := read_bound y hv
  have hh := read_bound y hw
  have H (j : ℕ) (z : ℝ) (hz : 2^j*y ≤ z) (hzx : z ≤ X) :
      |gap (readAt y u) (readAt y v) (readAt y w) z| ≤ (1/2:ℝ)^j * 2 + 4*δ := by
    induction j generalizing z with
    | zero =>
      rw [pow_zero,one_mul] at hz
      rw [pow_zero,one_mul]
      exact (gap_bound (hy₀.trans_le hz) hf hg hh).trans (by linarith)
    | succ j ih =>
      rw [pow_succ] at hz
      have hz' : 2^j*y ≤ z/2 := by linarith
      have hl : y ≤ z/2 :=
        (le_mul_of_one_le_left hy₀.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hz'
      have h₀ := hy₀.trans_le hl
      have h₁ : z/2 ≤ X := by linarith
      have hr : threshold (z/2) ≤ y :=
        exp_le_exp.mpr (sqrt_le_sqrt (log_le_log h₀ h₁))
      have HH := ho (z/2) y h₀ (hy.trans hl) hy hl
      have hstep := gap_double h₀ hf hg hh (HH u hu) (HH v hv) (HH w hw)
        (ht (z/2) y h₀ (hy.trans hl) hy hr hl u v w hu hv hw)
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hstep
      rw [pow_succ]
      exact hstep.trans (by linarith [ih _ hz' h₁])
  exact (H k X hx le_rfl).trans_lt (by unfold δ; linarith)

def centers (X : ℝ) := Icc 2 (⌊X⌋₊ - 1)
def corr (f g h : ℕ → ℝ) (X : ℝ) :=
  (∑ m ∈ centers X, f (m-1)*g m*h (m+1)) / X
def cost (f g : ℕ → ℝ) (X : ℝ) := avg (fun n => |f n - g n|) X

lemma corr_eq {f g h : ℕ → ℝ} (hf : f 0 = 0) (X : ℝ) :
    corr f g h X = avg (triple h g f) X := by
  have sub : Icc 3 ⌊X⌋₊ ⊆ Ioc 0 ⌊X⌋₊ := by
    intro n hn
    simp only [mem_Icc, mem_Ioc] at *
    omega
  rw [corr,avg,← sum_subset sub]
  · congr 1
    refine sum_bij (fun n _ => n+1) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [centers,mem_Icc] at *
      omega
    · intros i _ j _ h
      omega
    · intro n hn
      refine ⟨n-1,?_,?_⟩ <;> simp only [centers,mem_Icc] at * <;> omega
    · intro n _
      simp only [triple, Nat.add_sub_cancel,show n+1-2=n-1 by omega]
      ring
  · intro n hn hn'
    have h₀ : n-2 = 0 := by simp only [mem_Icc,mem_Ioc] at *; omega
    rw [triple, h₀, hf, mul_zero]

lemma cmp_avg {X : ℝ} (hx : 0 < X) (f g : ℕ → ℝ) :
    |avg f X - avg g X| ≤ cost f g X := by
  rw [avg,avg,cost,avg,← sub_div,abs_div,abs_of_pos hx,← sum_sub_distrib]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hx.le

lemma inject_sum {X : ℝ} {k : ℕ → ℕ} (hk : Set.InjOn k (centers X : Set ℕ))
    (hm : ∀ n ∈ centers X, k n ∈ Ioc 0 ⌊X⌋₊) (f g : ℕ → ℝ) :
    (∑ m ∈ centers X, |f (k m) - g (k m)|) ≤ ∑ m ∈ Ioc 0 ⌊X⌋₊, |f m - g m| := by
  calc
    _ = ∑ m ∈ (centers X).image k, |f m - g m| := (sum_image hk).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hm) (fun _ _ _ => abs_nonneg _)

lemma cmp_corr {X : ℝ} (hx : 0 < X) {f g h F G H : ℕ → ℝ}
    (hf : unitOn f X) (hg : unitOn g X) (hG : Disk G) (hH : Disk H) :
    |corr f g h X - corr F G H X| ≤ cost f F X + cost g G X + cost h H X := by
  have hm (m : ℕ) (he : m ∈ centers X) :
      m-1 ∈ Ioc 0 ⌊X⌋₊ ∧ m ∈ Ioc 0 ⌊X⌋₊ ∧ m+1 ∈ Ioc 0 ⌊X⌋₊ := by
    simp only [centers,mem_Icc,mem_Ioc] at *
    omega
  have h₁ := inject_sum (X:=X) (k:=fun m => m-1) (by
    intro i hi j hj h
    have := (hm i hi).1
    have := (hm j hj).1
    simp only [mem_Ioc] at *
    omega) (fun m he => (hm m he).1) f F
  have h₂ := inject_sum (X:=X) (k:=fun m => m) (fun _ _ _ _ h => h)
    (fun m he => (hm m he).2.1) g G
  have h₃ := inject_sum (X:=X) (k:=fun m => m+1) (fun _ _ _ _ he => Nat.succ.inj he)
    (fun m he => (hm m he).2.2) h H
  unfold corr cost avg
  rw [← sub_div,abs_div,abs_of_pos hx,← add_div,← add_div,← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) hx.le
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun m he => product_error (hf _ (hm m he).1) (hg _ (hm m he).2.1)
    (hG _) (hH _)

/-- A bounded observable approximable in mean by a test of large prime factors. -/
def Reads (f : ℝ → ℕ → ℝ) :=
  (∀ᶠ X : ℝ in atTop, unitOn (f X) X) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∃ u : ℕ → ℝ, Disk u ∧ cost (f X) (readAt (threshold X) u) X ≤ ε

theorem joint_limit {f g h : ℝ → ℕ → ℝ} (hf : Reads f) (hg : Reads g) (hh : Reads h) :
    Tendsto (fun X : ℝ => corr (f X) (g X) (h X) X -
      avg (f X) X * avg (g X) X * avg (h X) X) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/8
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),hf.1,hg.1,hf.2 δ hd,hg.2 δ hd,hh.2 δ hd,
    full_product hd] with X hx h₁ h₂ hF hG hH hc
  obtain ⟨u,hu,eu⟩ := hF
  obtain ⟨v,hv,ev⟩ := hG
  obtain ⟨w,hw,ew⟩ := hH
  let y := threshold X
  let F := readAt y u
  let G := readAt y v
  let H := readAt y w
  have hv' := read_bound y hv
  have hw' := read_bound y hw
  have h₃ := (cmp_corr hx (F:=F) (h:=h X) h₁ h₂ hv' hw').trans (add_le_add (add_le_add eu ev) ew)
  have h₄ := (product_error (avg_bound hx h₁) (avg_bound hx h₂)
    (avg_bound (f:=G) hx (fun n _ => hv' n)) (avg_bound (f:=H) hx (fun n _ => hw' n))).trans
    (add_le_add (add_le_add ((cmp_avg hx _ F).trans eu) ((cmp_avg hx _ G).trans ev))
      ((cmp_avg hx _ H).trans ew))
  have h₅ : |corr F G H X - avg F X * avg G X * avg H X| < δ := by
    rw [corr_eq (show F 0 = 0 by simp [F,readAt]),show avg F X * avg G X * avg H X =
      avg H X * avg G X * avg F X by ring]
    exact hc w v u hw hv hu
  rw [Real.dist_eq,sub_zero,abs_lt]
  rw [abs_le] at h₃ h₄
  rw [abs_lt] at h₅
  have hδ : 8*δ = ε := by unfold δ; ring
  constructor <;> linarith

lemma rough_factorization (y : ℝ) (n : ℕ) :
    (rough y n).factorization = n.factorization.filter (fun p : ℕ => y < (p:ℝ)) := by
  let a := n.factorization.filter (fun p : ℕ => y < (p:ℝ))
  have ht : a.prod (· ^ ·) = rough y n := by
    simp only [a,Finsupp.prod_filter_index,Finsupp.support_filter,Nat.support_factorization,rough]
  rw [← ht]
  apply Nat.factorization_prod_pow_eq_self
  intro p hp
  simp only [a,Finsupp.support_filter,Nat.support_factorization,mem_filter] at hp
  exact Nat.prime_of_mem_primeFactors hp.1

lemma rough_factors (y : ℝ) (n : ℕ) :
    (rough y n).primeFactors = n.primeFactors.filter (fun p : ℕ => y < (p:ℝ)) := by
  rw [← Nat.support_factorization,rough_factorization,Finsupp.support_filter,
    Nat.support_factorization]

lemma rough_le (y : ℝ) {n : ℕ} (hn : 0 < n) : rough y n ≤ n :=
  Nat.le_of_dvd hn ⟨smooth y n,by rw [mul_comm,parts_mul y hn]⟩

lemma rough_mem {X : ℝ} {n : ℕ} (hn : n ∈ Ioc 0 ⌊X⌋₊) :
    rough (threshold X) n ∈ Ioc 0 ⌊X⌋₊ := by
  obtain ⟨hp,hu⟩ := mem_Ioc.mp hn
  exact mem_Ioc.mpr ⟨(parts_pos _ hp).2,(rough_le _ hp).trans hu⟩

lemma threshold_log :
    Tendsto (fun X => log (threshold X) / log X) atTop (𝓝 0) := by
  refine (tendsto_sqrt_atTop.comp tendsto_log_atTop).inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  have hs := log_pos hx
  have hp := sqrt_pos.mpr hs
  dsimp [threshold]
  rw [log_exp, eq_div_iff hs.ne']
  field_simp
  nlinarith [sq_sqrt hs.le]

lemma reads_of_mass {f : ℝ → ℕ → ℝ}
    (hb : ∀ᶠ X in atTop, unitOn (f X) X)
    (he : Tendsto (fun X => cost (f X) (fun n => f X (rough (threshold X) n)) X)
      atTop (𝓝 0)) : Reads f := by
  refine ⟨hb,fun ε hε => ?_⟩
  filter_upwards [hb,he.eventually (gt_mem_nhds hε)] with X hu ht
  let u (n : ℕ) := if n ∈ Ioc 0 ⌊X⌋₊ then f X n else 0
  have hg : Disk u := by
    intro n
    unfold u
    split
    next h => exact hu n h
    next => simp
  refine ⟨u,hg,le_trans (le_of_eq ?_) ht.le⟩
  unfold cost avg
  congr 1
  refine sum_congr rfl fun n hn => ?_
  simp only [readAt,ite_eq_right (mem_Ioc.mp hn).1.ne',u,ite_eq_left (rough_mem hn)]

lemma reads_of_uniform {f : ℝ → ℕ → ℝ} {v : ℝ → ℝ}
    (hb : ∀ᶠ X in atTop, unitOn (f X) X)
    (hv : Tendsto v atTop (𝓝 0))
    (he : ∀ᶠ X in atTop, 0 ≤ v X ∧ ∀ n ∈ Ioc 0 ⌊X⌋₊,
      |f X n - f X (rough (threshold X) n)| ≤ v X) : Reads f := by
  refine reads_of_mass hb (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    unfold cost avg
    positivity
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with X he' hx
  rw [cost,avg,div_le_iff₀ hx]
  refine le_trans (sum_le_sum he'.2) ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) he'.1

def u (X : ℝ) (p : ℕ) := log (p:ℝ) / log X

lemma u_bounds {X : ℝ} (hx : 1 < X) {n : ℕ} (hn : n ∈ Ioc 0 ⌊X⌋₊)
    {p : ℕ} (hp : p ∈ n.primeFactors) : 0 ≤ u X p ∧ u X p ≤ 1 := by
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hp₂ : (p:ℝ) ≤ X := (Nat.le_floor_iff (zero_le_one.trans hx.le)).mp
    ((Nat.le_of_dvd (mem_Ioc.mp hn).1 (Nat.mem_primeFactors.mp hp).2.1).trans (mem_Ioc.mp hn).2)
  have hl := log_pos hx
  exact ⟨div_nonneg (log_nonneg hp₁) hl.le,
    (div_le_one hl).mpr (log_le_log (zero_lt_one.trans_le hp₁) hp₂)⟩

lemma log_budget {X : ℝ} (hx : 1 < X) {n : ℕ} (hn : n ∈ Ioc 0 ⌊X⌋₊) :
    (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * u X p) ≤ 1 := by
  simp only [u,← mul_div_assoc,← sum_div,sum_factor_log (mem_Ioc.mp hn).1]
  exact (div_le_one (log_pos hx)).mpr (log_le_log (by exact_mod_cast (mem_Ioc.mp hn).1)
    ((Nat.le_floor_iff (zero_le_one.trans hx.le)).mp (mem_Ioc.mp hn).2))

def square (X : ℝ) (n : ℕ) :=
  ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * (u X p)^2

def Z (X : ℝ) (n : ℕ) := square X n - 1 / 2

lemma sq_bounds {X : ℝ} (hx : 1 < X) {n : ℕ} (hn : n ∈ Ioc 0 ⌊X⌋₊) :
    0 ≤ square X n ∧ square X n ≤ 1 := by
  refine ⟨sum_nonneg (fun _ _ => by positivity),le_trans ?_ (log_budget hx hn)⟩
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (sq_le (u_bounds hx hn hp).1 (u_bounds hx hn hp).2) (Nat.cast_nonneg _)

lemma Z_unit : ∀ᶠ X : ℝ in atTop, unitOn (Z X) X := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx n hn
  obtain ⟨h₁,h₂⟩ := sq_bounds hx hn
  rw [Z,abs_le]
  constructor <;> linarith

theorem Z_reads : Reads Z := by
  refine reads_of_uniform Z_unit threshold_log ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  have ht : 0 ≤ log (threshold X) / log X := by
    rw [threshold,log_exp]
    exact div_nonneg (sqrt_nonneg _) (log_pos hx).le
  refine ⟨ht,fun n hn => ?_⟩
  let f (p : ℕ) := (n.factorization p:ℝ)*(u X p)^2
  have hr : square X (rough (threshold X) n) =
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ => threshold X < p), f p := by
    rw [square, rough_factors]
    refine sum_congr rfl fun p hp => ?_
    have h := (mem_filter.mp hp).2
    rw [rough_factorization,Finsupp.filter_apply_pos (fun q : ℕ => threshold X < q) n.factorization h]
  rw [Z,Z,sub_sub_sub_cancel_right,hr]
  change |(∑ p ∈ n.primeFactors, f p) - _| ≤ _
  rw [← sum_filter_add_sum_filter_not n.primeFactors (fun p : ℕ => threshold X < p) f, add_sub_cancel_left]
  have h₀ (p : ℕ) (_ : p ∈ n.primeFactors) : 0 ≤ f p := by unfold f; positivity
  rw [abs_of_nonneg (sum_nonneg (fun p hp => h₀ p (mem_filter.mp hp).1))]
  refine le_trans ?_ (mul_le_of_le_one_right ht (log_budget hx hn))
  rw [mul_sum, ← sum_filter_add_sum_filter_not n.primeFactors (fun p : ℕ => threshold X < p)
    (fun p => log (threshold X) / log X * ((n.factorization p:ℝ) * u X p))]
  apply le_add_of_nonneg_of_le
  · refine sum_nonneg fun p hp => mul_nonneg ht (mul_nonneg (Nat.cast_nonneg _)
      (u_bounds hx hn (mem_filter.mp hp).1).1)
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h,hl⟩ := mem_filter.mp hp
  have hu : u X p ≤ log (threshold X) / log X :=
    div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors h).pos) (le_of_not_gt hl)) (log_pos hx).le
  unfold f
  rw [sq,← mul_assoc,mul_comm _ (u X p)]
  exact mul_le_mul_of_nonneg_right hu
    (mul_nonneg (Nat.cast_nonneg _) (u_bounds hx hn h).1)

open AnalyticNumberTheory.PrimeDistribution

def M (X : ℝ) := ∑ p ∈ Nat.primesLE ⌊X⌋₊, log (p:ℝ) / p
def M₂ (X : ℝ) := ∑ p ∈ Nat.primesLE ⌊X⌋₊, log (p:ℝ)^2 / p
def charge (p : ℕ) := if p.Prime then log (p:ℝ) / p else 0

lemma sum_charge (X : ℝ) : (∑ p ∈ Icc 0 ⌊X⌋₊, charge p) = M X := by
  rw [M,Nat.primesLE_eq_filter_range,Nat.range_succ_eq_Icc_zero,sum_filter]
  rfl

lemma int_inv {X : ℝ} : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc 1 X) :=
  (show ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 X) from
    continuousOn_id.inv₀ fun _ ht => (zero_lt_one.trans_le ht.1).ne').integrableOn_Icc

lemma int_log {X : ℝ} : IntegrableOn (fun t : ℝ => t⁻¹ * log t) (Set.Icc 1 X) := by
  refine ContinuousOn.integrableOn_Icc ?_
  intro t ht
  have hn : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
  exact ((continuousAt_id.inv₀ hn).mul (continuousAt_log hn)).continuousWithinAt

lemma log_area {X : ℝ} (hx : 1 ≤ X) :
    (∫ t in Set.Ioc 1 X, t⁻¹ * log t) = (log X)^2 / 2 := by
  have hd : ∀ t ∈ Set.uIcc 1 X,
      HasDerivAt (fun t : ℝ => (log t)^2 / 2) (t⁻¹ * log t) t := by
    rw [Set.uIcc_of_le hx]
    intro t ht
    have hp := zero_lt_one.trans_le ht.1
    convert ((hasDerivAt_log hp.ne').pow 2).div_const (2:ℝ) using 1
    norm_num
    ring
  rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr int_log)]
  simp

lemma second_identity {X : ℝ} (hx : 1 ≤ X) :
    M₂ X = log X * M X - ∫ t in Set.Ioc 1 X, t⁻¹ * M t := by
  have hd : IntegrableOn (deriv log) (Set.Icc 1 X) := by
    simpa only [funext (fun x : ℝ => deriv_log (x:=x))] using
      (show IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc 1 X) from int_inv)
  have H := sum_mul_eq_sub_sub_integral_mul charge zero_le_one hx
    (fun t ht => (hasDerivAt_log (zero_lt_one.trans_le ht.1).ne').differentiableAt) hd
  simp only [log_one,zero_mul,sub_zero,Nat.floor_one,sum_charge,deriv_log] at H
  rw [← H,M₂,Nat.primesLE_eq_filter_range,Nat.range_succ_eq_Icc_zero,sum_filter]
  have hsub : Ioc 1 ⌊X⌋₊ ⊆ Icc 0 ⌊X⌋₊ := fun _ h => mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ioc.mp h).2⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun p _ => ?_
    unfold charge
    split <;> ring
  · intro p hp he
    apply ite_eq_right
    exact fun h => he (mem_Ioc.mpr ⟨h.one_lt,(mem_Icc.mp hp).2⟩)

theorem second_estimate {X : ℝ} (hx : 1 ≤ X) :
    |M₂ X - (log X)^2 / 2| ≤ 2 * mertensOneBound * log X := by
  let B := mertensOneBound
  let f : ℝ → ℝ := fun t => t⁻¹ * M t
  let g : ℝ → ℝ := fun t => t⁻¹ * log t
  let h : ℝ → ℝ := fun t => t⁻¹ * B
  have hi : IntegrableOn f (Set.Ioc 1 X) := by
    have hf := (integrableOn_mul_sum_Icc charge (m:=0) zero_le_one
      (int_inv (X:=X))).mono_set Set.Ioc_subset_Icc_self
    simpa only [sum_charge] using hf
  have hg : IntegrableOn g (Set.Ioc 1 X) := int_log.mono_set Set.Ioc_subset_Icc_self
  have hh : IntegrableOn h (Set.Ioc 1 X) :=
    ((int_inv (X:=X)).mono_set Set.Ioc_subset_Icc_self).mul_const B
  have h₀ (t : ℝ) (ht : t ∈ Set.Ioc 1 X) : g t - h t ≤ f t ∧ f t ≤ g t + h t := by
    have hp : 0 ≤ t⁻¹ := inv_nonneg.mpr (zero_le_one.trans ht.1.le)
    have hm : |M t - log t| ≤ B := abs_mertens_one_sub_log_le ht.1.le
    rw [abs_le] at hm
    dsimp [f,g,h]
    rw [← mul_sub,← mul_add]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) hp,mul_le_mul_of_nonneg_left (by linarith) hp⟩
  have hlo := setIntegral_mono_on (hg.sub hh) hi measurableSet_Ioc (fun t ht => (h₀ t ht).1)
  have hup := setIntegral_mono_on hi (hg.add hh) measurableSet_Ioc (fun t ht => (h₀ t ht).2)
  have hv : (∫ t in Set.Ioc 1 X, h t) = log X * B := by
    unfold h
    rw [integral_mul_const,← intervalIntegral.integral_of_le hx,
      integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hx),div_one]
  simp only [Pi.sub_apply,Pi.add_apply] at hlo hup
  rw [integral_sub hg hh,hv] at hlo
  rw [integral_add hg hh,hv] at hup
  have ht : (∫ t in Set.Ioc 1 X, g t) = (log X)^2 / 2 := log_area hx
  rw [ht] at hlo hup
  have ht' : |log X * (M X - log X)| ≤ log X * B := by
    rw [abs_mul,abs_of_nonneg (log_nonneg hx)]
    exact mul_le_mul_of_nonneg_left (abs_mertens_one_sub_log_le hx) (log_nonneg hx)
  rw [second_identity hx,abs_le]
  rw [abs_le] at ht'
  unfold f B at *
  constructor <;> linarith

lemma first_limit : Tendsto (fun X => M X / log X) atTop (𝓝 1) := by
  refine TripleDensity.transfer (g:=fun _ => 1) tendsto_const_nhds
    ((tendsto_const_nhds (x:=mertensOneBound)).div_atTop tendsto_log_atTop) ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  have hl := log_pos hx
  rw [← div_self hl.ne',div_sub_div_same,abs_div,abs_of_pos hl]
  exact div_le_div_of_nonneg_right (abs_mertens_one_sub_log_le hx.le) hl.le

lemma second_limit : Tendsto (fun X => M₂ X / (log X)^2) atTop (𝓝 (1/2)) := by
  refine TripleDensity.transfer (g:=fun _ => 1/2) tendsto_const_nhds
    ((tendsto_const_nhds (x:=2*mertensOneBound)).div_atTop tendsto_log_atTop) ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  have hl := log_pos hx
  rw [show 1/2 = (log X ^ 2 / 2) / log X ^ 2 by field_simp,div_sub_div_same,
    abs_div,abs_of_pos (pow_pos hl 2)]
  refine (div_le_div_of_nonneg_right (second_estimate hx.le) (sq_nonneg _)).trans_eq ?_
  field_simp

def distinct (w : ℕ → ℝ) (n : ℕ) := ∑ p ∈ n.primeFactors, w p

lemma distinct_sum (w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, distinct w n =
      ∑ p ∈ Nat.primesLE N, ((N / p : ℕ) : ℝ) * w p := by
  have h (n : ℕ) (hn : n ∈ Ioc 0 N) :
      n.primeFactors = (Nat.primesLE N).filter (· ∣ n) := by
    obtain ⟨hn,hl⟩ := mem_Ioc.mp hn
    ext p
    rw [mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
    exact ⟨fun ⟨hp,hd,_⟩ => ⟨⟨(Nat.le_of_dvd hn hd).trans hl,hp⟩,hd⟩,
      fun ⟨⟨_,hp⟩,hd⟩ => ⟨hp,hd,hn.ne'⟩⟩
  simp only [distinct]
  rw [sum_congr rfl (fun n hn => show (∑ p ∈ n.primeFactors, w p) =
    ∑ p ∈ Nat.primesLE N, if p ∣ n then w p else 0 by rw [h n hn,sum_filter]),sum_comm]
  exact sum_congr rfl fun p _ => by
    rw [← sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]

lemma avg_distinct {X : ℝ} (hx : 0 < X) {w : ℕ → ℝ}
    (hw : ∀ p ∈ Nat.primesLE ⌊X⌋₊, |w p| ≤ 1) :
    |avg (distinct w) X - ∑ p ∈ Nat.primesLE ⌊X⌋₊, w p / (p:ℝ)| ≤
      TripleDensity.count X / X := by
  rw [avg,distinct_sum,div_sub' hx.ne',abs_div,abs_of_pos hx]
  refine div_le_div_of_nonneg_right ?_ hx.le
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht : (∑ _ ∈ Nat.primesLE ⌊X⌋₊, (1:ℝ)) = TripleDensity.count X := by
    rw [sum_const,Nat.primesLE_card_eq_primeCounting,nsmul_eq_mul,mul_one,TripleDensity.count]
  refine (sum_le_sum ?_).trans_eq ht
  intro p hp
  rw [← Nat.floor_div_natCast, show X * (w p / p) = X / (p:ℝ) * w p by ring,
    ← sub_mul]
  refine mul_unit ?_ (hw p hp)
  have hl := Nat.floor_le (show 0 ≤ X/(p:ℝ) by positivity)
  have hg := Nat.lt_floor_add_one (X/(p:ℝ))
  rw [abs_le]
  constructor <;> linarith

theorem avg_distinct_limit {w : ℝ → ℕ → ℝ} {a : ℝ}
    (hw : ∀ᶠ X : ℝ in atTop, ∀ p ∈ Nat.primesLE ⌊X⌋₊, |w X p| ≤ 1)
    (ht : Tendsto (fun X : ℝ => ∑ p ∈ Nat.primesLE ⌊X⌋₊, w X p / (p:ℝ)) atTop (𝓝 a)) :
    Tendsto (fun X : ℝ => avg (distinct (w X)) X) atTop (𝓝 a) := by
  apply TripleDensity.transfer ht TripleDensity.count_small
  filter_upwards [eventually_gt_atTop (0:ℝ),hw] with X hx h
  exact avg_distinct hx h

lemma u_prime {X : ℝ} (hx : 1 < X) {p : ℕ} (hp : p ∈ Nat.primesLE ⌊X⌋₊) :
    0 ≤ u X p ∧ u X p ≤ 1 := by
  obtain ⟨hle,pr⟩ := Nat.mem_primesLE.mp hp
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast pr.pos
  exact ⟨div_nonneg (log_nonneg hp₁) (log_pos hx).le,(div_le_one (log_pos hx)).mpr
    (log_le_log (zero_lt_one.trans_le hp₁) ((Nat.le_floor_iff (zero_le_one.trans hx.le)).mp hle))⟩

lemma linear_avg : Tendsto (fun X => avg (distinct (u X)) X) atTop (𝓝 1) := by
  apply avg_distinct_limit
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx p hp
    rw [abs_of_nonneg (u_prime hx hp).1]
    exact (u_prime hx hp).2
  refine first_limit.congr fun X => ?_
  rw [M,sum_div]
  exact sum_congr rfl fun p _ => div_right_comm _ _ _

def u₂ (X : ℝ) (p : ℕ) := (u X p)^2

lemma square_avg : Tendsto (fun X => avg (distinct (u₂ X)) X) atTop (𝓝 (1/2)) := by
  apply avg_distinct_limit
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx p hp
    obtain ⟨h₀,h₁⟩ := u_prime hx hp
    unfold u₂
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le h₀ h₁).trans h₁
  refine second_limit.congr fun X => ?_
  rw [M₂,sum_div]
  exact sum_congr rfl fun p _ => by rw [u₂,u,div_pow,div_right_comm]

lemma factor_one {n p : ℕ} (hp : p ∈ n.primeFactors) : 1 ≤ (n.factorization p:ℝ) := by
  obtain ⟨pr,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  exact_mod_cast pr.factorization_pos_of_dvd hn hd

lemma distinct_budget {X : ℝ} (hx : 1 < X) {n : ℕ} (hn : n ∈ Ioc 0 ⌊X⌋₊) :
    distinct (u X) n ≤ 1 := by
  refine le_trans ?_ (log_budget hx hn)
  exact sum_le_sum fun p hp => le_mul_of_one_le_left (u_bounds hx hn hp).1 (factor_one hp)

lemma sq_delta {X : ℝ} (hx : 1 < X) {n : ℕ} (hn : n ∈ Ioc 0 ⌊X⌋₊) :
    |square X n - distinct (u₂ X) n| ≤ 1 - distinct (u X) n := by
  have hle : distinct (u₂ X) n ≤ square X n := by
    exact sum_le_sum fun p hp => le_mul_of_one_le_left (sq_nonneg _) (factor_one hp)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  refine le_trans ?_ (sub_le_sub (log_budget hx hn) le_rfl)
  unfold square distinct u₂
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hu⟩ := u_bounds hx hn hp
  simpa only [sub_mul,one_mul] using
    mul_le_mul_of_nonneg_left (sq_le hl hu) (sub_nonneg.mpr (factor_one hp))

lemma full_square : Tendsto (fun X => avg (square X) X) atTop (𝓝 (1/2)) := by
  apply TripleDensity.transfer square_avg (show
    Tendsto (fun X => 1 - avg (distinct (u X)) X) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub linear_avg)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  have hp := zero_lt_one.trans hx
  unfold avg
  rw [div_sub_div_same,abs_div,abs_of_pos hp,← sum_sub_distrib]
  refine le_trans (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun n hn => sq_delta hx hn)) hp.le) ?_
  rw [sum_sub_distrib,sub_div]
  refine sub_le_sub ?_ le_rfl
  exact ((div_le_one hp).mpr (by
    simpa [Nat.card_Ioc] using Nat.floor_le hp.le))

theorem Z_limit : Tendsto (fun X => avg (Z X) X) atTop (𝓝 0) := by
  have hh := (tendsto_nat_floor_div_atTop (R:=ℝ)).mul_const (1/2)
  have hl := full_square.sub hh
  rw [one_mul,sub_self] at hl
  refine hl.congr fun X => ?_
  rw [avg,avg]
  simp only [Z,sum_sub_distrib,sum_const,Nat.card_Ioc,tsub_zero,nsmul_eq_mul]
  ring

lemma corr_limit {f g h : ℝ → ℕ → ℝ} {a b c : ℝ}
    (hf : Reads f) (hg : Reads g) (hh : Reads h)
    (fa : Tendsto (fun X => avg (f X) X) atTop (𝓝 a))
    (gb : Tendsto (fun X => avg (g X) X) atTop (𝓝 b))
    (hc : Tendsto (fun X => avg (h X) X) atTop (𝓝 c)) :
    Tendsto (fun X => corr (f X) (g X) (h X) X) atTop (𝓝 (a*b*c)) := by
  simpa using (joint_limit hf hg hh).add ((fa.mul gb).mul hc)

end PrimeMomentsCenter
end



/-
SPDX-License-Identifier: Apache-2.0

Evaluate the two cumulative moments by scaling the second Mertens
estimate. A single possible prime at the upper boundary contributes a
vanishing error. The fixed window lies wholly above the rough cutoff.
-/

open Filter Finset Real Topology ShiftAffine PrimeMomentsCenter
open scoped Classical
noncomputable section
namespace CentralPrimeWindow

def cumul (r X : ℝ) :=
  ∑ p ∈ Nat.primesLE ⌊X⌋₊, if u X p ≤ r then (u X p)^2 / p else 0

lemma scaled {r : ℝ} (hr : 0 < r) :
    Tendsto (fun X : ℝ => M₂ (X^r) / (log X)^2) atTop (𝓝 (r^2 / 2)) := by
  have hl := (second_limit.comp (tendsto_rpow_atTop hr)).mul_const (r^2)
  rw [show (1:ℝ)/2 * r^2 = r^2/2 by ring] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  have h := log_pos hx
  simp only [Function.comp_apply,log_rpow (zero_lt_one.trans hx)]
  field_simp

lemma cumulative {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    Tendsto (cumul r) atTop (𝓝 (r^2 / 2)) := by
  refine (scaled hr).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  have hp := zero_lt_one.trans hx
  have he : (Nat.primesLE ⌊X⌋₊).filter (fun p => u X p ≤ r) =
      Nat.primesLE ⌊X^r⌋₊ := by
    ext p
    rw [mem_filter,Nat.mem_primesLE,Nat.mem_primesLE,
      Nat.le_floor_iff hp.le,Nat.le_floor_iff (rpow_nonneg hp.le _)]
    have h (hpr : Nat.Prime p) : u X p ≤ r ↔ (p:ℝ) ≤ X^r := by
      rw [u,div_le_iff₀ (log_pos hx),← log_rpow hp,
        log_le_log_iff (by exact_mod_cast hpr.pos) (rpow_pos_of_pos hp _)]
    refine ⟨fun ⟨⟨_,pr⟩,a⟩ => ⟨(h pr).mp a,pr⟩,fun ⟨a,pr⟩ => ⟨⟨?_,pr⟩,(h pr).mpr a⟩⟩
    exact a.trans ((rpow_le_rpow_of_exponent_le hx.le hu).trans_eq (rpow_one _))
  rw [cumul,← sum_filter,he,M₂,sum_div]
  exact sum_congr rfl fun p _ => by rw [u,div_pow,div_right_comm]

def edge (r X : ℝ) :=
  ∑ p ∈ Nat.primesLE ⌊X⌋₊, if u X p = r then (u X p)^2 / p else 0

lemma edge_limit {r : ℝ} (hr : 0 < r) : Tendsto (edge r) atTop (𝓝 0) := by
  have hl := (tendsto_const_nhds (x:=r^2)).div_atTop (tendsto_rpow_atTop hr)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · filter_upwards with X
    rw [edge,← sum_filter]
    exact sum_nonneg fun p _ => by positivity
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  rw [edge,← sum_filter]
  let s := (Nat.primesLE ⌊X⌋₊).filter fun p => u X p = r
  have eq (p : ℕ) (hp : p ∈ s) : (p:ℝ) = X^r := by
    obtain ⟨h,hu⟩ := mem_filter.mp hp
    have hh : 0 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp h).2.pos
    rw [u,div_eq_iff (log_pos hx).ne'] at hu
    exact log_injOn_pos hh (rpow_pos_of_pos (zero_lt_one.trans hx) _) (hu.trans
      (log_rpow (zero_lt_one.trans hx) _).symm)
  have hs : #s ≤ 1 := card_le_one.mpr fun a ha b hb =>
    Nat.cast_injective (R:=ℝ) ((eq a ha).trans (eq b hb).symm)
  refine (sum_le_card_nsmul s _ (r^2 / X^r) ?_).trans ?_
  · intro p hp
    rw [(mem_filter.mp hp).2,eq p hp]
  · rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hs)

def wt (X : ℝ) (p : ℕ) :=
  if 59/100 < u X p ∧ u X p < 61/100 then (u X p)^2 else 0

def J (X : ℝ) (m : ℕ) := distinct (wt X) m

lemma prime_mean : Tendsto (fun X : ℝ => ∑ p ∈ Nat.primesLE ⌊X⌋₊, wt X p / p)
    atTop (𝓝 (3/250)) := by
  have hl := ((cumulative (r:=61/100) (by norm_num) (by norm_num)).sub
    (cumulative (r:=59/100) (by norm_num) (by norm_num))).sub
      (edge_limit (r:=61/100) (by norm_num))
  rw [show (61/100:ℝ)^2/2 - (59/100)^2/2 - 0 = 3/250 by norm_num] at hl
  refine hl.congr fun X => ?_
  simp only [cumul,edge,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases ha : u X p ≤ 59/100
  · simp [wt,ha,not_lt.mpr ha,show u X p ≤ 61/100 by linarith,show u X p ≠ 61/100 by linarith]
  rcases lt_trichotomy (u X p) (61/100) with h|h|h
  · simp [wt,ha,lt_of_not_ge ha,h,h.le,h.ne]
  · simp [wt,h]
    norm_num
  · simp [wt,ha,not_le.mpr h,not_lt.mpr h.le,h.ne']

lemma wt_bounds {X : ℝ} {p : ℕ} (h : 0 ≤ u X p ∧ u X p ≤ 1) :
    |wt X p| ≤ u X p := by
  unfold wt
  split
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le h.1 h.2
  · rw [abs_zero]; exact h.1

theorem J_mean : Tendsto (fun X => avg (J X) X) atTop (𝓝 (3/250)) := by
  apply avg_distinct_limit _ prime_mean
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx p hp
  exact (wt_bounds (u_prime hx hp)).trans (u_prime hx hp).2

lemma J_unit : ∀ᶠ X in atTop, unitOn (J X) X := by
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx n hn
  unfold J distinct
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (distinct_budget hx hn))
  exact sum_le_sum fun p hp => wt_bounds (u_bounds hx hn hp)

lemma J_reads : Reads J := by
  apply reads_of_uniform J_unit (v:=fun _ => 0) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (1:ℝ),
    threshold_log.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 59/100))]
    with X hx hr
  refine ⟨le_rfl,fun n _ => ?_⟩
  have he : J X (rough (threshold X) n) = J X n := by
    unfold J distinct
    rw [rough_factors]
    apply sum_subset (filter_subset _ _)
    intro p hp h
    have hle : (p:ℝ) ≤ threshold X := le_of_not_gt fun hh => h (mem_filter.mpr ⟨hp,hh⟩)
    have hp' : 0 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hq : u X p < 59/100 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (log_le_log hp' hle) (log_pos hx).le) hr
    simp [wt,not_lt.mpr hq.le]
  rw [he,sub_self,abs_zero]

end CentralPrimeWindow
end

open CentralPrimeWindow

theorem Conjectures.Erdos.SmoothTriplesCentralWindowMoment : (by
  classical
  exact
    let N := fun X : ℝ => ⌊X⌋₊ - 1
    let u := fun (X : ℝ) (p : ℕ) => Real.log (p : ℝ) / Real.log X
    let J := fun (X : ℝ) (m : ℕ) =>
      ∑ p ∈ m.primeFactors, if 59/100 < u X p ∧ u X p < 61/100
        then (u X p)^2 else 0
    Filter.Tendsto (fun X : ℝ => (∑ n ∈ Finset.Icc 2 (N X),
      J X (n-1) * J X n * J X (n+1)) / X)
        Filter.atTop (nhds ((3/250 : ℝ)^3))) := by
  classical
  intro N u J
  have hl := corr_limit J_reads J_reads J_reads J_mean J_mean J_mean
  rw [← sq,← pow_succ] at hl
  exact hl
