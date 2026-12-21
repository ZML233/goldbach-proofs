import Mathlib

noncomputable section
open MeasureTheory Real Filter Finset
namespace SimplexGram
variable {n : ℕ} {a b u x U : ℝ} {f : ℝ → ℝ}

-- Extend the one-dimensional kernel continuously by zero on the negative half-line.
def d (a x : ℝ) := 1 - exp (-a*x)
def g (a b x : ℝ) := d a x * d b x
def F (a b x : ℝ) := dslope (d a) 0 (max x 0) * d b (max x 0)

lemma Fc (a b : ℝ) : Continuous (F a b) := by
  have hd : Differentiable ℝ (d a) := by unfold d; fun_prop
  have hc : Continuous (dslope (d a) 0) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x; exact continuousAt_dslope_same.mpr (hd 0)
    · exact (continuousAt_dslope_of_ne hx).mpr (hd.continuous.continuousAt)
  unfold F d at *
  fun_prop

lemma Fz (a b x : ℝ) (hx : x ≤ 0) : F a b x = 0 := by
  simp [F, max_eq_right hx, d]

lemma Fp (a b : ℝ) (hx : 0 < x) : F a b x = g a b x / x := by
  simp [F, max_eq_left hx.le, dslope_of_ne _ hx.ne', slope_def_field, d, g]
  ring

lemma Fx (a b : ℝ) (hx : 0 ≤ x) : x * F a b x = g a b x := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [g,d]
  rw [Fp a b h, mul_div_cancel₀ _ h.ne']

def rest (u : ℝ) (y : Fin n → ℝ) := u - ∑ j, y j
def W (f : ℝ → ℝ) (u : ℝ) (y : Fin n → ℝ) := (∏ j, f (y j)) * f (rest u y)
def I (f : ℝ → ℝ) (u : ℝ) (n : ℕ) := ∫ y : Fin n → ℝ, W f u y

lemma box (h0 : ∀ x ≤ 0, f x = 0) {y : Fin n → ℝ} (h : W f u y ≠ 0) :
    0 < u ∧ y ∈ Set.Icc (fun _ => 0) (fun _ => u) := by
  have hy (i : Fin n) : 0 ≤ y i := by
    by_contra! hn
    exact h (by unfold W; rw [prod_eq_zero (mem_univ i) (h0 _ hn.le), zero_mul])
  have hs : ∑ j, y j < u := by
    by_contra! hn
    exact h (by unfold W rest; rw [h0 _ (sub_nonpos.mpr hn), mul_zero])
  exact ⟨lt_of_le_of_lt (sum_nonneg fun i _ => hy i) hs, hy,
    fun i => le_trans (single_le_sum (f := y) (fun j _ => hy j) (mem_univ i)) hs.le⟩

lemma WI (hf : Continuous f) (h0 : ∀ x ≤ 0, f x = 0) (u : ℝ)
    {w : (Fin n → ℝ) → ℝ} (hw : Continuous w) :
    Integrable (fun y => w y * W f u y) := by
  have hc : Continuous (fun y => w y * W f u y) := by unfold W rest; fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := fun _ => (0:ℝ)) (b := fun _ => u))
  intro y hy
  exact (box h0 (show W f u y ≠ 0 from fun h => hy (by simp [h]))).2

lemma Iz (h0 : ∀ x ≤ 0, f x = 0) (hu : u ≤ 0) (n : ℕ) : I f u n = 0 := by
  have hw (y : Fin n → ℝ) : W f u y = 0 := by
    by_contra h
    exact hu.not_gt (box h0 h).1
  simp [I,hw]

-- Splitting off any free coordinate preserves volume. Reflection in its fiber
-- exchanges it with the residual coordinate, so all first moments coincide.
def D (f : ℝ → ℝ) (u : ℝ) (h : ℝ → ℝ → ℝ) (p : ℝ × (Fin n → ℝ)) :=
  h p.1 (rest (u-p.1) p.2) * f p.1 * W f (u-p.1) p.2

lemma splitMoment (hf : Continuous f) (h0 : ∀ x ≤ 0, f x = 0) (u : ℝ)
    (i : Fin (n+1)) (h : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry h)) :
    Integrable (D (n := n) f u h) (volume.prod volume) ∧
    (∫ y : Fin (n+1) → ℝ, h (y i) (rest u y) * W f u y) =
    ∫ p : ℝ × (Fin n → ℝ), D f u h p ∂volume.prod volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have eq : D f u h ∘ e = fun y => h (y i) (rest u y) * W f u y := by
    funext y
    change h (y i) (rest (u-y i) (fun j => y (i.succAbove j))) * f (y i) *
      W f (u-y i) (fun j => y (i.succAbove j)) = _
    unfold W rest
    rw [Fin.prod_univ_succAbove (fun j => f (y j)) i, Fin.sum_univ_succAbove y i, ← sub_sub]
    ring
  constructor
  · apply (he.integrable_comp_emb e.measurableEmbedding).mp
    rw [eq]
    apply WI hf h0
    exact hc.comp (show Continuous (fun y : Fin (n+1) → ℝ => (y i, rest u y)) by
      unfold rest; fun_prop)
  · rw [← he.integral_comp' (D f u h)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (congrFun eq y).symm)

def J (f : ℝ → ℝ) (u : ℝ) (n : ℕ) (x : ℝ) := x * f x * I f (u-x) n

lemma moment (hf : Continuous f) (h0 : ∀ x ≤ 0, f x = 0) (u : ℝ) (n : ℕ) :
    Integrable (J f u n) ∧
    u * I f u (n+1) = ((n:ℝ)+2) * ∫ x, J f u n x := by
  let h : ℝ → ℝ → ℝ := fun x _ => x
  let r : ℝ → ℝ → ℝ := fun _ y => y
  have hd (i : Fin (n+1)) := splitMoment hf h0 u i h continuous_fst
  have hr := splitMoment hf h0 u (0 : Fin (n+1)) r continuous_snd
  have ej : (fun x => ∫ y : Fin n → ℝ, D f u h (x,y)) = J f u n := by
    funext x
    simp only [D, h, J, I, integral_const_mul]
  have ed : (∫ p : ℝ × (Fin n → ℝ), D f u h p ∂volume.prod volume) =
      ∫ x, J f u n x := by
    rw [integral_prod _ (hd 0).1, ej]
  have er : (∫ y : Fin (n+1) → ℝ, rest u y * W f u y) = ∫ x, J f u n x := by
    refine hr.2.trans (Eq.trans ?_ ed)
    rw [integral_prod_symm _ hr.1, integral_prod_symm _ (hd 0).1]
    apply integral_congr_ae
    filter_upwards with y
    rw [← integral_sub_left_eq_self (fun x => D f u h (x,y)) volume (rest u y)]
    apply integral_congr_ae
    filter_upwards with x
    have h1 : rest (u-x) y = rest u y - x := by unfold rest; ring
    have h2 : rest (u-(rest u y-x)) y = x := by unfold rest; ring
    simp only [D, r, h, W, h1, h2]
    ring
  refine ⟨ej ▸ (hd 0).1.integral_prod_left, ?_⟩
  have wi (i : Fin (n+1)) (_ : i ∈ univ) :
      Integrable (fun y : Fin (n+1) → ℝ => y i * W f u y) :=
    WI hf h0 u (continuous_apply i)
  have wr : Integrable (fun y : Fin (n+1) → ℝ => rest u y * W f u y) :=
    WI hf h0 u (by unfold rest; fun_prop)
  have ec (i : Fin (n+1)) : (∫ y : Fin (n+1) → ℝ, y i * W f u y) =
      ∫ x, J f u n x := (hd i).2.trans ed
  unfold I
  rw [← integral_const_mul]
  have et (y : Fin (n+1) → ℝ) : u * W f u y =
      (∑ i, y i * W f u y) + rest u y * W f u y := by
    rw [← sum_mul]; unfold rest; ring
  simp_rw [et]
  rw [integral_add (integrable_finsetSum _ wi) wr, integral_finsetSum _ wi, er]
  simp [ec]
  ring

def lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
  if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
open Classical in
def mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
  let x := lift k u y
  if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
def phi := fun (k : ℕ) (a : ℝ) (x : Fin (k+1) → ℝ) =>
  (∏ i, (1-Real.exp (-a*x i)))/a^2
def T := fun (a b u : ℝ) (k : ℕ) => mass k u (fun x => phi k a x * phi k b x)
def G := fun a b u : ℝ => (1-Real.exp (-(a+b)*u))/(a*b*(a+b))

def K (a b : ℝ) := a^2*b^2
def v (a b u : ℝ) (n : ℕ) := I (F a b) u n / (K a b * ((n+1).factorial:ℝ))

lemma Teq (a b u : ℝ) (n : ℕ) (y : Fin n → ℝ) :
    T a b u n y = W (F a b) u y / (K a b * ((n+1).factorial:ℝ)) := by
  classical
  let z := lift n u y
  have hp (p : ℝ → ℝ) : ∏ i, p (z i) = (∏ j, p (y j))*p (rest u y) := by
    rw [Fin.prod_univ_castSucc]
    simp [z,lift,rest]
  unfold T mass
  dsimp only
  rw [show W (F a b) u y = ∏ i, F a b (z i) from (hp _).symm]
  split_ifs with h
  · have he : ∏ i, F a b (z i) = ∏ i, (d a (z i) * d b (z i)) / z i :=
      prod_congr rfl fun i _ => Fp a b (h i)
    rw [he,prod_div_distrib,prod_mul_distrib]
    simp only [z,phi,d,K,div_eq_mul_inv,mul_inv_rev]
    ring
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (mem_univ i) (show F a b (z i) = 0 from Fz a b _ hi),zero_div]

lemma TI (a b u : ℝ) (n : ℕ) : Integrable (T a b u n) := by
  have h := WI (n := n) (Fc a b) (Fz a b) u (continuous_const (y := (1:ℝ)))
  simp only [one_mul] at h
  simp_rw [show T a b u n = fun y => W (F a b) u y / (K a b * ((n+1).factorial:ℝ))
    from funext (Teq a b u n)]
  exact h.div_const _

lemma Tv (a b u : ℝ) (n : ℕ) : (∫ y, T a b u n y) = v a b u n := by
  simp only [Teq, integral_div, v, I]

lemma vbase (a b : ℝ) (hu : 0 ≤ u) : u * v a b u 0 = g a b u / K a b := by
  have vol : volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ).toReal = 1
    simp
  simp [v, I, W, rest, integral_const, vol, ← mul_div_assoc, Fx a b hu]

-- The sum of the coordinates is u. The number of equal moments cancels
-- the extra factorial factor in the next term.
lemma vstep (a b u : ℝ) (n : ℕ) :
    IntegrableOn (fun x => g a b x * v a b (u-x) n) (Set.Icc 0 u) ∧
    u * v a b u (n+1) = ∫ x in Set.Icc 0 u, g a b x * v a b (u-x) n := by
  let c := K a b * ((n+1).factorial:ℝ)
  have hm := moment (Fc a b) (Fz a b) u n
  have eq : Set.EqOn (fun x => J (F a b) u n x / c)
      (fun x => g a b x * v a b (u-x) n) (Set.Icc 0 u) := by
    intro x hx
    simp only [J, Fx a b hx.1, v, c, mul_div_assoc]
  refine ⟨(hm.1.div_const c).integrableOn.congr_fun eq measurableSet_Icc, ?_⟩
  have ez (x : ℝ) (hx : x ∉ Set.Icc 0 u) : J (F a b) u n x / c = 0 := by
    by_cases h : x ≤ 0
    · simp [J,Fz a b x h]
    have hu : u ≤ x := le_of_not_gt fun hh => hx ⟨le_of_not_ge h, hh.le⟩
    simp [J,Iz (Fz a b) (sub_nonpos.mpr hu)]
  rw [← setIntegral_congr_fun measurableSet_Icc eq,
    setIntegral_eq_integral_of_forall_compl_eq_zero ez, integral_div]
  unfold v
  rw [← mul_div_assoc, hm.2, Nat.factorial_succ (n+1)]
  push_cast
  rw [show (n:ℝ)+1+1 = n+2 by ring, mul_left_comm (K a b)]
  exact mul_div_mul_left _ c (by positivity : (n:ℝ)+2 ≠ 0)


-- Reflection cancels the mixed exponential before integration.
lemma refl (a b u x : ℝ) :
    g a b x - g a b (u-x) * exp (-(a+b)*x) =
      d (a+b) u - d b u * exp (-a*x) - d a u * exp (-b*x) := by
  have ea (c : ℝ) : exp (-c*(u-x))*exp (-c*x) = exp (-c*u) := by
    rw [← exp_add]; congr 1; ring
  have es (y : ℝ) : exp (-(a+b)*y) = exp (-a*y) * exp (-b*y) := by
    rw [← exp_add]; congr 1; ring
  unfold g d
  rw [es x,es u,← ea a,← ea b]
  ring

lemma Gstep (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) :
    u * G a b u = g a b u / K a b + ∫ x in Set.Icc 0 u, g a b x * G a b (u-x) := by
  have ex (c : ℝ) (hc : 0 < c) : (∫ x in (0:ℝ)..u, exp (-c*x)) = d c u / c := by
    rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr hc.ne'), integral_exp]
    simp [d,div_eq_mul_inv]
    ring
  let H := fun x => g a b (u-x) * exp (-(a+b)*x)
  have hi : (∫ x in (0:ℝ)..u, g a b x * d (a+b) (u-x)) =
      u * d (a+b) u - d b u * (d a u / a) - d a u * (d b u / b) := by
    have hc : Continuous H := by unfold H g d; fun_prop
    have hg : Continuous (g a b) := by unfold g d; fun_prop
    have he (x : ℝ) : g a b x * d (a+b) (u-x) = g a b x - H (u-x) := by
      simp [H,d,mul_sub]
    simp_rw [he]
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
      ((show Continuous (fun x => H (u-x)) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_comp_sub_left H, sub_self, sub_zero,
      ← intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    unfold H
    simp_rw [refl a b u]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ex a ha, ex b hb, sub_zero, smul_eq_mul]
  change u * (d (a+b) u / (a*b*(a+b))) = _ +
    ∫ x in Set.Icc 0 u, g a b x * (d (a+b) (u-x) / (a*b*(a+b)))
  simp_rw [← mul_div_assoc]
  rw [integral_div, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu, hi]
  unfold g K
  field_simp
  ring

-- On [0,U] the Volterra averaging operator has norm at most d a U < 1.
lemma dn (ha : 0 < a) (hx : 0 ≤ x) : 0 ≤ d a x :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx))

lemma dl (a x : ℝ) : d a x < 1 := sub_lt_self _ (exp_pos _)

lemma vn (ha : 0 < a) (hb : 0 < b) (u : ℝ) (n : ℕ) : 0 ≤ v a b u n := by
  have hp (x : ℝ) : 0 ≤ F a b x := by
    rcases le_or_gt x 0 with h | h
    · exact le_of_eq (Fz a b x h).symm
    rw [Fp a b h]
    exact div_nonneg (mul_nonneg (dn ha h.le) (dn hb h.le)) h.le
  unfold v I K
  apply div_nonneg _ (by positivity)
  exact integral_nonneg fun y => mul_nonneg (prod_nonneg fun i _ => hp (y i)) (hp _)

def err (a b u : ℝ) (n : ℕ) := G a b u - ∑ k ∈ range n, v a b u k

lemma errStep (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) (n : ℕ) :
    u * err a b u (n+1) = ∫ x in Set.Icc 0 u, g a b x * err a b (u-x) n := by
  have hh : IntegrableOn (fun x => g a b x * G a b (u-x)) (Set.Icc 0 u) :=
    (show Continuous (fun x => g a b x * G a b (u-x)) by unfold G g d; fun_prop).integrableOn_Icc
  have hv (i : ℕ) (_ : i ∈ range n) := (vstep a b u i).1
  unfold err
  simp only [sum_range_succ', mul_sub, mul_add, mul_sum]
  rw [Gstep ha hb hu, vbase a b hu, integral_sub hh (integrable_finsetSum _ hv),
    integral_finsetSum _ hv]
  simp_rw [(vstep a b u _).2]
  ring

lemma bound (ha : 0 < a) (hb : 0 < b) (hU : 0 < U) (n : ℕ)
    (hu : 0 ≤ u) (huU : u ≤ U) :
    |err a b u n| ≤ 1 / (a*b*(a+b)) * d a U ^ n := by
  have hq := dn ha hU.le
  induction n generalizing u with
  | zero =>
    simp only [err, range_zero, sum_empty, sub_zero, pow_zero, mul_one]
    change |d (a+b) u / (a*b*(a+b))| ≤ _
    rw [abs_of_nonneg (div_nonneg (dn (add_pos ha hb) hu) (by positivity))]
    exact div_le_div_of_nonneg_right (dl _ _).le (by positivity)
  | succ n ih =>
    rcases hu.eq_or_lt with h|h
    · subst u
      simp [err,G,v,Iz (Fz a b) le_rfl]
      positivity
    apply le_of_mul_le_mul_right _ h
    rw [mul_comm |err _ _ _ _|, ← abs_of_pos h, ← abs_mul, abs_of_pos h, errStep ha hb hu]
    have hm : volume (Set.Icc 0 u) < ⊤ := isCompact_Icc.measure_lt_top
    have he : volume.real (Set.Icc 0 u) = u := by rw [volume_real_Icc, sub_zero, max_eq_left hu]
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := 1 / (a*b*(a+b)) * d a U ^ (n+1)) hm ?_).trans (by rw [he])
    intro x hx
    have hxU := hx.2.trans huU
    have hg : g a b x ≤ d a U := by
      apply le_trans (mul_le_of_le_one_right (dn ha hx.1) (dl b x).le)
      exact sub_le_sub_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hxU (neg_nonpos.mpr ha.le))) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ g a b x from mul_nonneg (dn ha hx.1) (dn hb hx.1)),
      pow_succ, ← mul_assoc, mul_comm _ (d a U)]
    exact mul_le_mul hg (ih (sub_nonneg.mpr hx.2) ((sub_le_self _ hx.1).trans huU))
      (abs_nonneg _) hq

lemma target :
    ∀ a b : ℝ, 0 < a → 0 < b →
      (∀ u : ℝ, 0 < u →
        (∀ k, MeasureTheory.Integrable (T a b u k)) ∧
        HasSum (fun k => ∫ y, T a b u k y) (G a b u)) ∧
      (∀ U ε : ℝ, 0 < U → 0 < ε → ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
        ∀ u : ℝ, 0 < u → u ≤ U →
        |(∑ k ∈ Finset.range n, ∫ y, T a b u k y) - G a b u| ≤ ε) := by
  intro a b ha hb
  have lim (U : ℝ) (hU : 0 < U) :
      Tendsto (fun n : ℕ => 1 / (a*b*(a+b)) * d a U ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (dn ha hU.le) (dl a U)).const_mul
      (1 / (a*b*(a+b)))
  constructor
  · intro u hu
    refine ⟨TI a b u, ?_⟩
    simp_rw [Tv]
    rw [hasSum_iff_tendsto_nat_of_nonneg (vn ha hb u)]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(lim u hu).eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq,abs_sub_comm]
    exact lt_of_le_of_lt (bound ha hb hu n hu.le le_rfl) hn
  · intro U ε hU hε
    obtain ⟨m,hm⟩ := eventually_atTop.1 ((lim U hU).eventually (gt_mem_nhds hε))
    refine ⟨m, ?_⟩
    intro n hn u hu huU
    simp_rw [Tv]
    rw [abs_sub_comm]
    exact (bound ha hb hU n hu.le huU).trans (hm n hn).le

end SimplexGram
end

theorem Conjectures.Goldbach.RoughSimplexLaplaceGram : (by
  classical
  exact
    let lift := fun (k : ℕ) (u : ℝ) (y : Fin k → ℝ) (i : Fin (k+1)) =>
      if h : i.val < k then y ⟨i.val,h⟩ else u - ∑ j, y j
    let mass := fun (k : ℕ) (u : ℝ) (f : (Fin (k+1) → ℝ) → ℝ) (y : Fin k → ℝ) =>
      let x := lift k u y
      if ∀ i, 0 < x i then f x / (((k+1).factorial:ℝ) * ∏ i, x i) else 0
    let phi := fun (k : ℕ) (a : ℝ) (x : Fin (k+1) → ℝ) =>
      (∏ i, (1-Real.exp (-a*x i)))/a^2
    let T := fun (a b u : ℝ) (k : ℕ) => mass k u (fun x => phi k a x * phi k b x)
    let G := fun a b u : ℝ => (1-Real.exp (-(a+b)*u))/(a*b*(a+b))
    ∀ a b : ℝ, 0 < a → 0 < b →
      (∀ u : ℝ, 0 < u →
        (∀ k, MeasureTheory.Integrable (T a b u k)) ∧
        HasSum (fun k => ∫ y, T a b u k y) (G a b u)) ∧
      (∀ U ε : ℝ, 0 < U → 0 < ε → ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
        ∀ u : ℝ, 0 < u → u ≤ U →
        |(∑ k ∈ Finset.range n, ∫ y, T a b u k y) - G a b u| ≤ ε)) := by
  exact SimplexGram.target
