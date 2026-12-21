import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Stages
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Geom
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Split
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Gap
import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.S4Mob

section
noncomputable section
open MeasureTheory Filter V17 Finset
open scoped Classical
namespace SM4

private lemma short_first_moment (hp : ProductEst) (hd : DistEst) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ K in atTop, ∀ s : ℂ, 1 ≤ s.re →
      ‖s‖ ≤ 1000 * Real.log (h K) →
      (∫ x, ‖D K x / prodL K x s‖ ∂μ K) ≤ A * (1 + ‖s‖) := by
  obtain ⟨P, hP, hp⟩ := hp
  obtain ⟨B, c, _, hc, hd⟩ := hd
  refine ⟨P * Real.exp (B / 4), by positivity, ?_⟩
  have hlog := h_tendsto.eventually
    (Real.isLittleO_log_id_atTop.bound (show 0 < c / 1000 by positivity))
  filter_upwards [hp, hd, hlog, h_tendsto.eventually_ge_atTop 1] with K hprod hdist hl hh
  intro s hs hsize
  change ‖Real.log (h K)‖ ≤ c / 1000 * ‖h K‖ at hl
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hh), Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hh)] at hl
  have hds := hdist s hs (by linarith only [hl, hsize])
  have hns := Real.log_nonneg (show 1 ≤ 1 + ‖s‖ by linarith [norm_nonneg s])
  refine ((hprod.2 s hs).2).trans ?_
  rw [mul_assoc, ← Real.exp_log (show 0 < 1 + ‖s‖ by positivity), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hds, hns])) hP.le

private lemma short_markov {K : ℕ} {f : X K → ℝ} {t M : ℝ}
    (hi : Integrable f (μ K)) (hn : ∀ x, 0 ≤ f x) (ht : 0 < t)
    (he : (∫ x, f x ∂μ K) ≤ M) :
    (μ K).real {x | t ≤ f x} ≤ M / t := by
  apply (le_div_iff₀' ht).mpr
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hi t).trans he

private lemma short_union {K : ℕ} {E a b c d : Set (X K)} {A B C D R : ℝ}
    (hs : E ⊆ a ∪ b ∪ c ∪ d)
    (ha : (μ K).real a ≤ A / R) (hb : (μ K).real b ≤ B / R)
    (hc : (μ K).real c ≤ C / R) (hd : (μ K).real d ≤ D / R) :
    (μ K).real E ≤ (A + B + C + D) / R := by
  rw [add_div, add_div, add_div]
  refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans (add_le_add ?_ hd))
  refine (measureReal_union_le _ _).trans (add_le_add ?_ hc)
  exact (measureReal_union_le _ _).trans (add_le_add ha hb)

private lemma short_coeff {A B P u n : ℝ} (hA : 0 < A) (hB : 0 < B) (hP : 0 < P)
    (hu : 1 ≤ u) (hn : n = 100 * u) :
    A * (1+n) + B * (1+n)^2 + P + 10^7 ≤
      (A * 100 + B * 100^2 + P + 10^7) * (1+u)^2 := by
  have h1 : 1 ≤ (1+u)^2 := by nlinarith
  have h2 : 1+n ≤ 100*(1+u) := by linarith
  have h3 : 1+n ≤ 100*(1+u)^2 := by nlinarith
  have h4 : (1+n)^2 ≤ 100^2*(1+u)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h2 2
  rw [add_mul, add_mul, add_mul, mul_assoc A, mul_assoc B]
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h3 hA.le)
    (mul_le_mul_of_nonneg_left h4 hB.le)) (le_mul_of_one_le_right hP.le h1))
    (le_mul_of_one_le_right (by positivity) h1)

private lemma short_test_factor {u R : ℝ} {s : ℂ} (hu : 1 ≤ u)
    (hs : s.re = 100*u) (hr : R = Real.exp (u/1000)) (M : ℝ) (hM : 0 ≤ M) :
    M * Real.exp (-s.re/4) / (R^2)⁻¹ ≤ M / R := by
  subst R
  rw [div_inv_eq_mul, mul_assoc, div_eq_mul_inv M, ← Real.exp_neg, ← Real.exp_nat_mul,
    ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hM
  apply Real.exp_le_exp.mpr
  rw [hs]
  norm_num
  linarith

private lemma short_sample_factor {H R n : ℝ} (hh : 0 < H) (hr : 1 ≤ R) (hn : 0 ≤ n) :
    10^7 * (1+n)^2 / H / (R*(1+n)/Real.sqrt H)^2 ≤ 10^7 / R := by
  have hr0 := zero_lt_one.trans_le hr
  rw [div_pow, Real.sq_sqrt hh.le, mul_pow]
  calc
    _ = 10^7 / R^2 := by field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) hr0
      nlinarith

theorem ngshort_of_scalar
    (hscalar : ∀ᶠ u : ℝ in atTop, ∀ K m : ℕ, u ≤ 10 * Real.log (h K) → 1 ≤ h K →
      ∀ x : X K, 0 < S K x → D K x ≠ 0 →
      let s : ℂ := ((100 * u : ℝ) : ℂ)
      let R := Real.exp (u / 1000)
      prodL K x s ≠ 0 →
      ‖sample K m x s‖ ≤ 10 * S K x →
      ‖D K x / prodL K x s‖ ≤ R →
      ‖(s * test K x s - prodL K x s) / D K x‖ ≤ (R ^ 2)⁻¹ →
      ‖(D K x)⁻¹‖ ≤ R * (h K) ^ (1/4 : ℝ) →
      ‖test K x s - sample K m x s‖ ≤ R * (1 + ‖s‖) / Real.sqrt (h K) →
      Dratio K x < Real.exp u)
    (hsamp : Sampling) (htest : TestEst) (hprod : ProductEst) (hdist : DistEst) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, ∀ u : ℝ, 1 ≤ u → u ≤ 10 * Real.log (h K) →
      (μ K).real {x | Real.exp u ≤ Dratio K x} ≤ C * (1 + u)^2 * Real.exp (-u/1000) := by
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1 hscalar
  obtain ⟨A, hA, hfirst⟩ := short_first_moment hprod hdist
  obtain ⟨B, hB, ht⟩ := htest
  obtain ⟨P, hP, hp⟩ := hprod
  let C := A * 100 + B * 100^2 + P + 10^7
  have hC : 0 < C := by unfold C; positivity
  refine ⟨max C (Real.exp (u₀ / 1000)), lt_max_of_lt_left hC, ?_⟩
  filter_upwards [eventually_ge_atTop 2, h_tendsto.eventually_ge_atTop 1,
    hsamp.1, hfirst, ht, hp] with K hK hh hf hfirstK htK hpK
  obtain ⟨m, hm⟩ := hf
  have hh0 := zero_lt_one.trans_le hh
  intro u hu hlimit
  let R := Real.exp (u / 1000)
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (by linarith)
  have hR0 := zero_lt_one.trans_le hR
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  by_cases hlarge : u₀ ≤ u
  case neg =>
    refine measureReal_le_one.trans ((le_div_iff₀ hR0).mpr ?_)
    rw [one_mul]
    have hsmall : R ≤ Real.exp (u₀/1000) := Real.exp_le_exp.mpr (by linarith)
    exact (hsmall.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (by positivity) (by nlinarith))
  let s : ℂ := ((100 * u : ℝ) : ℂ)
  have hs : s.re = 100*u := Complex.ofReal_re _
  have hn : ‖s‖ = 100*u := by
    rw [show s = ((100 * u : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 100*u)]
  have hs2 : 2 ≤ s.re := by linarith only [hu, hs]
  have hs1 : 1 ≤ s.re := by linarith only [hs2]
  have hsize : ‖s‖ ≤ 1000 * Real.log (h K) := by linarith only [hn, hlimit]
  have hi : Integrable (fun x => ‖D K x / prodL K x s‖) (μ K) :=
    ((continuous_D hK).div (continuous_prodL hK hs1)
      (fun x => prodL_ne_zero hK x hs1)).norm.integrableOn_Icc
  have ha := short_markov hi (fun _ => norm_nonneg _) hR0 (hfirstK s hs1 hsize)
  obtain ⟨hit, het⟩ := htK s hs2
  have hb := (short_markov hit (fun _ => norm_nonneg _)
    (show 0 < (R^2)⁻¹ by positivity) het).trans
    (short_test_factor hu hs rfl _ (by positivity))
  have hii : Integrable (fun x => ‖(D K x)⁻¹‖) (μ K) :=
    ((continuous_D hK).inv₀ (D_ne_zero hK)).norm.integrableOn_Icc
  have hc := short_markov hii (fun _ => norm_nonneg _)
    (show 0 < R * (h K)^(1/4 : ℝ) by positivity) hpK.1
  rw [mul_div_mul_right _ _ (show (h K)^(1/4 : ℝ) ≠ 0 by positivity)] at hc
  obtain ⟨his, hes⟩ := hsamp.2.2.2 hK hm hs2
  have hd := (short_markov his (fun _ => sq_nonneg _)
    (show 0 < (R * (1+‖s‖) / Real.sqrt (h K))^2 by positivity) hes).trans
    (short_sample_factor hh0 hR (norm_nonneg s))
  refine (short_union ?_ ha hb hc hd).trans (div_le_div_of_nonneg_right
    ((short_coeff hA hB hP hu hn).trans (mul_le_mul_of_nonneg_right
      (le_max_left C _) (sq_nonneg _))) hR0.le)
  intro x hx
  change Real.exp u ≤ Dratio K x at hx
  have hS : 0 < S K x := by
    have hne : S K x ≠ 0 := by
      intro hz
      rw [Dratio, hz, div_zero] at hx
      exact (Real.exp_pos u).not_ge hx
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
  by_contra hbad
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hbad
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hbad
  have hsm := hsamp.2.2.1 hK hm x (100*u) (by linarith only [hu])
  refine hx.not_gt (hu₀ u hlarge K m hlimit hh x hS (D_ne_zero hK x)
    (prodL_ne_zero hK x hs1) hsm h₁.le h₂.le h₃.le ?_)
  exact le_of_sq_le_sq h₄.le (by positivity)

end SM4
end
end

section
noncomputable section
open MeasureTheory Filter V17 Finset
open scoped Classical
namespace SM4

lemma eventually_fine_for_modes (hs : Sampling) (l : ℕ) :
    ∀ᶠ K in atTop, ∃ m, Fine K m ∧ 2 * N l + 1 ≤ m := by
  filter_upwards [hs.1, h_tendsto.eventually_ge_atTop
    (100 * ((2 * N l + 1 : ℕ) : ℝ))] with K hgrid hlarge
  obtain ⟨m, hm⟩ := hgrid
  refine ⟨m, hm, ?_⟩
  have hle : ((2 * N l + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
    linarith only [hlarge, hm.2.1]
  exact_mod_cast hle

private lemma mode_norm_ge_one {l : ℕ} (hl : 2 ≤ l) (k : ℤ) :
    1 ≤ ‖zetaPt l k‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  simp only [zetaPt, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]
  exact one_le_pow₀ hl'

private lemma mode_sq_bound (s d p t b : ℂ) (hs : 1 ≤ ‖s‖) (hd : d ≠ 0) :
    ‖p / (s * d)‖ ^ 2 ≤
      4 * (‖b‖ ^ 2 / ‖d‖ ^ 2 + ‖(t - b) / d‖ ^ 2 + ‖(s * t - p) / d‖ ^ 2) := by
  have hs0 : s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hs)
  have he : p / (s * d) = b / d + (t - b) / d - ((s * t - p) / d) / s := by
    field_simp
    ring
  have htri : ‖p / (s * d)‖ ≤
      ‖b / d‖ + ‖(t - b) / d‖ + ‖(s * t - p) / d‖ := by
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
    rw [norm_div _ s]
    exact div_le_self (norm_nonneg _) hs
  rw [← div_pow, ← norm_div]
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  generalize ‖b / d‖ = u
  generalize ‖(t - b) / d‖ = v
  generalize ‖(s * t - p) / d‖ = w
  linarith only [sq_nonneg (u - v), sq_nonneg (u + v - w), sq_nonneg w]

lemma besselValue_le_of_sample_errors (hs : Sampling) {K m l : ℕ}
    (hK : 2 ≤ K) (hm : Fine K m) (hl : 2 ≤ l) (hn : 2 * N l + 1 ≤ m) (x : X K)
    (hd : ∑ k ∈ modes l, ‖(test K x (zetaPt l k) - sample K m x (zetaPt l k)) /
      D K x‖ ^ 2 ≤ 1 / 2)
    (hc : ∑ k ∈ modes l, ‖(zetaPt l k * test K x (zetaPt l k) -
      prodL K x (zetaPt l k)) / D K x‖ ^ 2 ≤ 1 / 2) :
    besselValue K l x ≤ 400 * (S K x / ‖D K x‖) ^ 2 + 4 := by
  have hb := hs.2.1 hK hm (show 0 < l by omega) hn x
  have hb' := div_le_div_of_nonneg_right hb (sq_nonneg ‖D K x‖)
  rw [mul_div_assoc] at hb'
  calc
    besselValue K l x ≤ ∑ k ∈ modes l, 4 *
        (‖sample K m x (zetaPt l k)‖ ^ 2 / ‖D K x‖ ^ 2 +
        ‖(test K x (zetaPt l k) - sample K m x (zetaPt l k)) / D K x‖ ^ 2 +
        ‖(zetaPt l k * test K x (zetaPt l k) - prodL K x (zetaPt l k)) / D K x‖ ^ 2) :=
      sum_le_sum fun k _ => mode_sq_bound _ _ _ _ _ (mode_norm_ge_one hl k) (D_ne_zero hK x)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_div, div_pow]
      linarith only [hb', hd, hc]

theorem sampleBessel_of_errors
    (disc : Sampling → ProductEst → ∀ l : ℕ, 2 ≤ l → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ K in atTop, ∀ m, Fine K m →
        (μ K).real {x | 1 / 2 < ∑ k ∈ modes l, ‖(test K x (zetaPt l k) -
          sample K m x (zetaPt l k)) / D K x‖ ^ 2} ≤ δ)
    (cont : TestEst → ∀ δ : ℝ, 0 < δ → ∀ᶠ l : ℕ in atTop, ∀ᶠ K in atTop,
      (μ K).real {x | 1 / 2 < ∑ k ∈ modes l, ‖(zetaPt l k * test K x (zetaPt l k) -
        prodL K x (zetaPt l k)) / D K x‖ ^ 2} ≤ δ) :
    Sampling → TestEst → ProductEst → SampleBessel := by
  intro hs ht hp δ hδ
  filter_upwards [eventually_ge_atTop (2 : ℕ), cont ht (δ / 2) (half_pos hδ)] with l hl hc
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_fine_for_modes hs l,
    disc hs hp l hl (δ / 2) (half_pos hδ), hc] with K hK hgrid hd hcK
  obtain ⟨m, hm, hn⟩ := hgrid
  refine (measureReal_mono (μ := μ K) ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hd m hm) hcK).trans (add_halves δ).le))
  intro x hx
  by_contra hbad
  obtain ⟨hdx, hcx⟩ := not_or.mp hbad
  exact (not_lt_of_ge (besselValue_le_of_sample_errors hs hK hm hl hn x
    (le_of_not_gt hdx) (le_of_not_gt hcx))) hx

end SM4
end
end

section
noncomputable section
open MeasureTheory Filter V17 Finset
open scoped Classical
namespace SM4

private lemma div_bessel_sq {K : ℕ} {x : X K} {t : ℝ} (hK : 2 ≤ K)
    (hs : 0 < S K x) (hx : Real.exp (-4*t) ≤ Dratio K x) :
    (S K x / ‖D K x‖)^2 ≤ Real.exp (8*t) := by
  have hd : 0 < ‖D K x‖ := norm_pos_iff.mpr (D_ne_zero hK x)
  rw [Dratio, neg_mul, Real.exp_neg, le_div_iff₀ hs,
    inv_mul_le_iff₀ (Real.exp_pos _)] at hx
  have hr : S K x / ‖D K x‖ ≤ Real.exp (4*t) := (div_le_iff₀ hd).mpr hx
  calc
    _ ≤ (Real.exp (4*t))^2 := pow_le_pow_left₀ (div_nonneg hs.le hd.le) hr 2
    _ = Real.exp (8*t) := by rw [sq, ← Real.exp_add]; ring_nf

theorem divergence_of_bessel :
    RootCover → RootEst → RootBessel → SampleBessel → Divergence := by
  intro hcover hroot hrb hsb t ht
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let δ : ℝ := 1/t^2/4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨m, hm⟩ := hcover δ hδ
  let η : ℝ := δ / ((m:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  let good (l K : ℕ) : Prop :=
    1/100 ≤ (μ K).real {x | rootSum K l x ≤ -10*(l:ℝ)} ∧
    (μ K).real {x | rootSum K l x ≤ -10*(l:ℝ) ∧
      besselValue K l x < Real.exp (l:ℝ)} ≤ η ∧
    (μ K).real {x | 400*(S K x / ‖D K x‖)^2 + 4 < besselValue K l x} ≤ η
  have hl : ∀ᶠ l : ℕ in atTop, 400*Real.exp (8*t)+4 < Real.exp (l:ℝ) ∧
      ∀ᶠ K in atTop, good l K := by
    filter_upwards [(Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (400*Real.exp (8*t)+4)), hroot, hrb η hη, hsb η hη]
      with l hex h1 h2 h3
    exact ⟨hex, h1.and (h2.and h3)⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 hl
  obtain ⟨E, hcard, hmin, hmiss⟩ := hm L
  have hall : ∀ᶠ K in atTop, ∀ l ∈ E, good l K :=
    (eventually_all_finset E).2 fun l he => (hL l (hmin l he)).2
  filter_upwards [hall, eventually_ge_atTop 2, eventually_S_lower] with K hg hK hs
  let miss : Set (X K) := {x | ∀ l ∈ E, -10*(l:ℝ) < rootSum K l x}
  let bad (l : ℕ) : Set (X K) :=
    {x | rootSum K l x ≤ -10*(l:ℝ) ∧ besselValue K l x < Real.exp (l:ℝ)} ∪
    {x | 400*(S K x / ‖D K x‖)^2 + 4 < besselValue K l x}
  have hsub : {x | Real.exp (-4*t) ≤ Dratio K x} ⊆ miss ∪ ⋃ l ∈ E, bad l := by
    intro x hx
    by_cases hmemb : x ∈ miss
    · exact Or.inl hmemb
    change ¬ (∀ l ∈ E, -10*(l:ℝ) < rootSum K l x) at hmemb
    push Not at hmemb
    obtain ⟨l, he, hdown⟩ := hmemb
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨l, he, ?_⟩)
    rcases lt_or_ge (besselValue K l x) (Real.exp (l:ℝ)) with hlt | hge
    · exact Or.inl ⟨hdown, hlt⟩
    have hh := geom_h_pos hK
    have hpos : 0 < S K x := lt_of_lt_of_le (by positivity) (hs x)
    have hsq := div_bessel_sq hK hpos (t := t) hx
    exact Or.inr (lt_of_le_of_lt
      (add_le_add_left (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 400)) 4)
      ((hL l (hmin l he)).1.trans_le hge))
  have hbad (l : ℕ) (he : l ∈ E) : (μ K).real (bad l) ≤ η + η :=
    (measureReal_union_le _ _).trans (add_le_add (hg l he).2.1 (hg l he).2.2)
  calc
    _ ≤ (μ K).real (miss ∪ ⋃ l ∈ E, bad l) := measureReal_mono hsub
    _ ≤ (μ K).real miss + (μ K).real (⋃ l ∈ E, bad l) := measureReal_union_le _ _
    _ ≤ δ + ∑ l ∈ E, (μ K).real (bad l) :=
      (add_le_add (hmiss K fun l he => (hg l he).1) (measureReal_biUnion_finset_le E bad))
    _ ≤ δ + ∑ _l ∈ E, (η + η) := by gcongr with l he; exact hbad l he
    _ = δ + (m:ℝ)*(η+η) := by rw [sum_const, hcard, nsmul_eq_mul]
    _ ≤ 1/t^2 := by
      have heq : ((m:ℝ)+1)*η = δ := mul_div_cancel₀ δ (by positivity)
      have hfour : 4*δ = 1/t^2 := by unfold δ; ring
      linarith only [heq, hfour, hδ, hη]

end SM4
end
end

section
noncomputable section
open V17 MeasureTheory Filter Finset
open scoped Classical
namespace SM4

variable {K l : ℕ}

private lemma tailPoint_re (hl : 2 ≤ l) (k : ℤ) : 1 ≤ (zetaPt l k).re := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have ha : 1 ≤ A l := one_le_pow₀ hl'
  simpa [zetaPt] using ha

private lemma tailFac_eq (K l p : ℕ) (k : ℤ) :
    fac K p (zetaPt l k) = (q K l p : ℂ) * mask K l p k := by
  unfold fac zetaPt q mask e
  rw [Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_neg, div_mul_eq_mul_div, ← Complex.exp_add]
  congr 2
  ring

private def tailPart (P : Finset ℕ) (x : X K) (s : ℂ) : ℂ :=
  ∏ p ∈ P, (1 - mult K x p * fac K p s)⁻¹

private lemma tailBand_eq (x : X K) (k : ℤ) :
    Rband K l x k = tailPart (band K l) x (zetaPt l k) := by
  apply prod_congr rfl
  intro p hp
  obtain ⟨hpk, hpr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  rw [tailFac_eq, mult_at_prime x hpr hpk, ph, mul_assoc, mul_left_comm]

private lemma tailBand_ne (hK : 2 ≤ K) (hl : 2 ≤ l) (x : X K) (k : ℤ) :
    Rband K l x k ≠ 0 := by
  rw [tailBand_eq]
  apply prod_ne_zero_iff.mpr
  intro p hp
  exact inv_ne_zero (prodL_factor_ne_zero hK
    (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1) x (tailPoint_re hl k))

private lemma tailPart_gap (hK : 2 ≤ K) (x : X K) {P : Finset ℕ}
    (hP : P ⊆ Nat.primesLE K) {s t : ℂ} (hs : 1 ≤ s.re) (ht : 1 ≤ t.re) :
    Real.log ‖tailPart P x t‖ - Real.log ‖tailPart P x s‖ =
      ∑ p ∈ P, logGap (fac K p s) (fac K p t) (x (Fin.ofNat (K+1) p)) := by
  have hn {z : ℂ} (hz : 1 ≤ z.re) (p : ℕ) (hp : p ∈ P) :
      ‖(1 - mult K x p * fac K p z)⁻¹‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (inv_ne_zero (prodL_factor_ne_zero hK
      (Nat.prime_of_mem_primesLE (hP hp)) x hz))
  unfold tailPart
  rw [norm_prod, norm_prod, Real.log_prod (hn ht), Real.log_prod (hn hs),
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hpk, hpr⟩ := Nat.mem_primesLE.mp (hP hp)
  rw [mult_at_prime x hpr hpk, norm_inv, norm_inv, Real.log_inv, Real.log_inv, logGap]
  ring

theorem tailLog_zero_eq_sum {K l : ℕ} (hK : 2 ≤ K) (hl : 2 ≤ l) (x : X K) :
    tailLog K l x 0 =
      ∑ p ∈ Nat.primesLE K, logGap (fac K p 1) (fac K p (zetaPt l 0))
        (x (Fin.ofNat (K+1) p)) := by
  rw [tailLog, div_self (tailBand_ne hK hl x 0), norm_one, Real.log_one, sub_zero,
    norm_div, Real.log_div (norm_ne_zero_iff.mpr (prodL_ne_zero hK x (tailPoint_re hl 0)))
      (norm_ne_zero_iff.mpr (D_ne_zero hK x))]
  exact tailPart_gap hK x (P := Nat.primesLE K) (Subset.rfl)
    (s := 1) (by simp) (tailPoint_re hl 0)

theorem tailLog_succ_sub_eq_sum {K l : ℕ} (hK : 2 ≤ K) (hl : 2 ≤ l)
    (x : X K) (k : ℤ) :
    tailLog K l x (k+1) - tailLog K l x k =
      ∑ p ∈ Nat.primesLE K \ band K l,
        logGap (fac K p (zetaPt l k)) (fac K p (zetaPt l (k+1)))
          (x (Fin.ofNat (K+1) p)) := by
  have expand (j : ℤ) :
      tailLog K l x j =
        (Real.log ‖prodL K x (zetaPt l j)‖ - Real.log ‖D K x‖) -
        (Real.log ‖Rband K l x j‖ - Real.log ‖Rband K l x 0‖) := by
    rw [tailLog, norm_div, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr (prodL_ne_zero hK x (tailPoint_re hl j)))
        (norm_ne_zero_iff.mpr (D_ne_zero hK x)),
      Real.log_div (norm_ne_zero_iff.mpr (tailBand_ne hK hl x j))
        (norm_ne_zero_iff.mpr (tailBand_ne hK hl x 0))]
  have hsub : band K l ⊆ Nat.primesLE K := filter_subset _ _
  rw [expand, expand, tailBand_eq x (k+1), tailBand_eq x k]
  calc
    _ = (Real.log ‖tailPart (Nat.primesLE K) x (zetaPt l (k+1))‖ -
          Real.log ‖tailPart (Nat.primesLE K) x (zetaPt l k)‖) -
        (Real.log ‖tailPart (band K l) x (zetaPt l (k+1))‖ -
          Real.log ‖tailPart (band K l) x (zetaPt l k)‖) := by
      unfold prodL tailPart
      abel
    _ = _ := by
      rw [tailPart_gap hK x (Subset.rfl) (tailPoint_re hl k) (tailPoint_re hl (k+1)),
        tailPart_gap hK x hsub (tailPoint_re hl k) (tailPoint_re hl (k+1)),
        ← sum_sdiff hsub, add_sub_cancel_right]

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical Topology
namespace SM4

lemma fac_norm_le_three_quarters {K p : ℕ} {s : ℂ}
    (hK : 2 ≤ K) (hp : p.Prime) (hs : 1 ≤ s.re) :
    ‖fac K p s‖ ≤ 3 / 4 := by
  have hy : 0 ≤ y K p :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (geom_h_pos hK).le
  rw [fac_norm_formula]
  refine le_trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    (EulerTail.radius_le hp.two_le)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy)

theorem fac_logGap_sq_sum_le {K : ℕ} {s t : ℂ} (P : Finset ℕ)
    (hP : P ⊆ Nat.primesLE K) (hK : 2 ≤ K) (hs : 1 ≤ s.re) (ht : 1 ≤ t.re) :
    let Y := fun x : X K => ∑ p ∈ P,
      logGap (fac K p s) (fac K p t) (x (Fin.ofNat (K+1) p))
    Integrable (fun x => Y x ^ 2) (μ K) ∧
      (∫ x, Y x ^ 2 ∂μ K) ≤ 16 * ∑ p ∈ P, ‖fac K p s - fac K p t‖ ^ 2 := by
  intro Y
  let f := fun p => logGap (fac K p s) (fac K p t)
  let B := fun p => 4 * ‖fac K p s - fac K p t‖
  have hp (p : ℕ) (h : p ∈ P) := Nat.mem_primesLE.mp (hP h)
  have h₁ (p : ℕ) (h : p ∈ P) := fac_norm_le_three_quarters hK (hp p h).2 hs
  have h₂ (p : ℕ) (h : p ∈ P) := fac_norm_le_three_quarters hK (hp p h).2 ht
  have hf (p : ℕ) (h : p ∈ P) : Continuous (f p) :=
    continuous_logGap (h₁ p h) (h₂ p h)
  constructor
  · have hY : Continuous Y := continuous_finsetSum P fun p h =>
      (hf p h).comp (continuous_apply (Fin.ofNat (K+1) p))
    exact (hY.pow 2).integrableOn_Icc
  · refine (coord_sq_sum_le (K := K) P f B (fun p h => (hp p h).1)
      (fun p h => (hf p h).measurable)
      (fun p h => integral_logGap (h₁ p h) (h₂ p h))
      (fun p h => abs_logGap_le (h₁ p h) (h₂ p h))).trans_eq ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun p _ => by dsimp [B]; ring

theorem eventually_zetaPt_zero_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ K : ℕ in atTop, ‖zetaPt l 0‖ ≤ c * h K :=
  Eventually.of_forall fun l => (h_tendsto.const_mul_atTop hc).eventually_ge_atTop ‖zetaPt l 0‖

theorem tendsto_log_zetaPt_zero (C : ℝ) (hC : 0 < C) :
    Tendsto (fun l : ℕ => (C + 2 * Real.log (1 + ‖zetaPt l 0‖)) / (l : ℝ)^2)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun l : ℕ => (C + 18) / (l : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' ?_ ?_ ht
  · exact Eventually.of_forall fun l => div_nonneg
      (add_nonneg hC.le (mul_nonneg (by norm_num)
        (Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _))))) (sq_nonneg _)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with l hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := lt_of_lt_of_le zero_lt_one hl1
  have hn : ‖zetaPt l 0‖ = (l : ℝ)^8 := by
    simp [zetaPt, tau, A]
  have hlog : Real.log (1 + ‖zetaPt l 0‖) ≤ 1 + 8 * (l : ℝ) := by
    rw [hn]
    refine (Real.log_le_log (by positivity) (show 1 + (l : ℝ)^8 ≤ 2 * (l : ℝ)^8 by
      linarith [one_le_pow₀ hl1 (n := 8)])).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hl0, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [sq, ← div_div, div_le_div_iff_of_pos_right hl0, div_le_iff₀ hl0]
  nlinarith [mul_le_mul_of_nonneg_left hl1 hC.le]

end SM4
end
end

section
noncomputable section
open Finset MeasureTheory Filter V17
open scoped Classical
namespace SM4

private lemma tailAdj_y_bounds {K p : ℕ} (hK : 2 ≤ K) (hp : p ∈ Nat.primesLE K) :
    0 ≤ y K p ∧ y K p ≤ 1 := by
  obtain ⟨hpK, hpr⟩ := Nat.mem_primesLE.mp hp
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
  exact ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (geom_h_pos hK).le,
    (div_le_one (geom_h_pos hK)).mpr (Real.log_le_log hpos (by exact_mod_cast hpK))⟩

private lemma tailAdj_fac_step (K p l : ℕ) (k : ℤ) :
    fac K p (zetaPt l (k+1)) = fac K p (zetaPt l k) *
      Complex.exp (Complex.I * ((-(8*Real.pi) * y K p : ℝ) : ℂ)) := by
  unfold fac
  rw [div_mul_eq_mul_div, ← Complex.exp_add]
  congr 2
  unfold zetaPt tau
  push_cast
  ring

private lemma tailAdj_sq {K p l : ℕ} (k : ℤ) {B : ℝ} (hy : 0 ≤ y K p)
    (hb : Real.exp (-A l * y K p) ≤ B) :
    ‖fac K p (zetaPt l k) - fac K p (zetaPt l (k+1))‖^2 ≤
      (32 * B)^2 * (y K p ^ 2 / (p : ℝ)) := by
  have hphase : ‖1 - Complex.exp (Complex.I * ((-(8*Real.pi) * y K p : ℝ) : ℂ))‖
      ≤ 32 * y K p := by
    rw [norm_sub_rev]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 8*Real.pi),
      abs_of_nonneg hy]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hy
  have hfac : ‖fac K p (zetaPt l k)‖ ≤ B / Real.sqrt p := by
    rw [fac_norm_formula, show (zetaPt l k).re = A l by simp [zetaPt]]
    exact div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _)
  have hB := (Real.exp_pos _).trans_le hb
  rw [tailAdj_fac_step, ← mul_one_sub, norm_mul]
  calc
    _ ≤ (B / Real.sqrt p * (32 * y K p))^2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul hfac hphase (norm_nonneg _) (by positivity)) 2
    _ = _ := by rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring

private lemma tailAdj_sum {K l : ℕ} (hK : 2 ≤ K) (k : ℤ) (T : Finset ℕ)
    {d B : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ht : ∀ p ∈ T, p ∈ Nat.primesLE K ∧ y K p ≤ d ∧ Real.exp (-A l * y K p) ≤ B) :
    (∑ p ∈ T, ‖fac K p (zetaPt l k) - fac K p (zetaPt l (k+1))‖^2) ≤
      (32 * B)^2 * (2 * d^2) := by
  have hs : T ⊆ (Nat.primesLE K).filter (fun p => y K p ≤ d) := by
    intro p hp
    exact mem_filter.mpr ⟨(ht p hp).1, (ht p hp).2.1⟩
  calc
    _ ≤ (32 * B)^2 * ∑ p ∈ T, y K p ^ 2 / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun p hp => ?_
      exact tailAdj_sq k (tailAdj_y_bounds hK (ht p hp).1).1 (ht p hp).2.2
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity)).trans
        (sum_y_sq_div_prime_le hK hd hd1)) (sq_nonneg _)

private lemma tailAdj_exp_high {l : ℕ} (hl : 2 ≤ l) {u : ℝ}
    (hu : 1 / (l : ℝ)^4 < u) : Real.exp (-A l * u) ≤ 2 / (N l : ℝ) := by
  have hl0 : 0 < (l : ℝ)^4 := by positivity
  have hmul : (l : ℝ)^4 ≤ A l * u := by
    have h := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hl0).mp hu).le hl0.le
    unfold A
    linarith only [h]
  have he : 1 ≤ Real.exp ((l : ℝ)^4) := Real.one_le_exp_iff.mpr hl0.le
  have hn : 1 ≤ (N l : ℝ) := he.trans (Nat.le_ceil _)
  have hn' : (N l : ℝ) ≤ 2 * Real.exp ((l : ℝ)^4) := by
    unfold N
    exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans (by linarith)
  rw [neg_mul]
  refine (Real.exp_le_exp.mpr (neg_le_neg hmul)).trans ?_
  rw [Real.exp_neg, ← one_div]
  exact (div_le_div_iff₀ (Real.exp_pos _) (zero_lt_one.trans_le hn)).mpr
    (by simpa only [one_mul] using hn')

theorem tailLog_adjacent_weight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, 2 ≤ l → ∀ K : ℕ, 2 ≤ K → ∀ k : ℤ,
      (∑ p ∈ Nat.primesLE K \ band K l,
        ‖fac K p (zetaPt l k) - fac K p (zetaPt l (k+1))‖^2) ≤ C / (N l : ℝ)^2 := by
  refine ⟨10240, by norm_num, ?_⟩
  intro l hl K hK k
  have hn : 1 ≤ (N l : ℝ) :=
    (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (l : ℝ)^4)).trans (Nat.le_ceil _)
  have hn0 : 0 < (N l : ℝ) := zero_lt_one.trans_le hn
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => y K p ≤ 1 / (N l : ℝ))]
  refine le_trans (add_le_add
    (tailAdj_sum (l := l) (B := 1) (d := 1 / (N l : ℝ)) hK k _
      (by positivity) ((div_le_one hn0).mpr hn) ?_)
    (tailAdj_sum (l := l) (B := 2 / (N l : ℝ)) (d := 1) hK k _
      zero_lt_one le_rfl ?_)) ?_
  · intro p hp
    obtain ⟨hp', hy⟩ := mem_filter.mp hp
    have hmem := (mem_sdiff.mp hp').1
    refine ⟨hmem, hy, Real.exp_le_one_iff.mpr ?_⟩
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold A; positivity))
      (tailAdj_y_bounds hK hmem).1
  · intro p hp
    obtain ⟨hp', hy⟩ := mem_filter.mp hp
    obtain ⟨hmem, hout⟩ := mem_sdiff.mp hp'
    refine ⟨hmem, (tailAdj_y_bounds hK hmem).2, tailAdj_exp_high hl ?_⟩
    exact lt_of_not_ge fun h => hout (mem_filter.mpr ⟨hmem, (lt_of_not_ge hy).le, h⟩)
  · exact le_of_eq (by ring)

end SM4
end
end
