import Mathlib

open Set Metric Complex

namespace ERHalfplane

-- An exhaustion by discs tangent to the imaginary axis. Normalize all
-- local primitives at 1 so that uniqueness applies on every overlap.
private theorem primitive (f : ℂ → ℂ) (hf : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
    (b : ℂ) :
    ∃ G : ℂ → ℂ, G 1 = b ∧ ∀ z : ℂ, 0 < z.re → HasDerivAt G (f z) z := by
  let U := fun r : ℝ => ball (r : ℂ) r
  have pos (r : ℝ) {z : ℂ} (hz : z ∈ U r) : 0 < z.re := by
    have h := mem_ball.mp hz
    rw [dist_comm, dist_eq_norm] at h
    have h' := (re_le_norm ((r : ℂ) - z)).trans_lt h
    rw [sub_re, ofReal_re] at h'
    linarith
  have localPrim (r : ℝ) :
      ∃ g : ℂ → ℂ, g 1 = b ∧ ∀ z ∈ U r, HasDerivAt g (f z) z := by
    have hd : DifferentiableOn ℂ f (ball (r : ℂ) r) :=
      fun z hz => (hf z (pos r hz)).differentiableWithinAt
    exact hd.isExactOn_ball.with_val_at 1 b
  choose g norm derivs using localPrim
  let ρ := fun z : ℂ => (z.re ^ 2 + z.im ^ 2) / z.re + 1
  have big (z : ℂ) (hz : 0 < z.re) : 1 ≤ ρ z := by
    dsimp [ρ]
    exact le_add_of_nonneg_left (by positivity)
  have inside (z : ℂ) (hz : 0 < z.re) : z ∈ U (ρ z) := by
    have hr : 0 < ρ z := lt_of_lt_of_le zero_lt_one (big z hz)
    rw [show U (ρ z) = ball (ρ z : ℂ) (ρ z) from rfl, mem_ball,
      Complex.dist_eq_re_im, ofReal_re, ofReal_im, sub_zero, Real.sqrt_lt' hr]
    have hmul : (ρ z - 1) * z.re = z.re ^ 2 + z.im ^ 2 := by
      dsimp [ρ]
      rw [add_sub_cancel_right, div_mul_cancel₀ _ hz.ne']
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have base (r : ℝ) (hr : 1 ≤ r) : (1 : ℂ) ∈ U r := by
    have hp : 0 < r := by linarith
    change (1 : ℂ) ∈ ball (r : ℂ) r
    rw [mem_ball, Complex.dist_eq_re_im, one_re, one_im, ofReal_re,
      ofReal_im, Real.sqrt_lt' hp]
    nlinarith
  refine ⟨fun z => g (ρ z) z, norm _, ?_⟩
  intro z hz
  apply (derivs _ z (inside z hz)).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.eventually_mem (inside z hz)] with w hw
  have hw' := pos _ hw
  have ho : IsOpen (U (ρ w) ∩ U (ρ z)) := isOpen_ball.inter isOpen_ball
  have hc : Convex ℝ (U (ρ w) ∩ U (ρ z)) := (convex_ball _ _).inter (convex_ball _ _)
  have heq : EqOn (g (ρ w)) (g (ρ z)) (U (ρ w) ∩ U (ρ z)) :=
    ho.eqOn_of_deriv_eq hc.isPreconnected
      (fun x hx => (derivs _ x hx.1).differentiableAt.differentiableWithinAt)
      (fun x hx => (derivs _ x hx.2).differentiableAt.differentiableWithinAt)
      (fun x hx => (derivs _ x hx.1).deriv.trans (derivs _ x hx.2).deriv.symm)
      (show (1 : ℂ) ∈ U (ρ w) ∩ U (ρ z) from ⟨base _ (big w hw'), base _ (big z hz)⟩)
      ((norm _).trans (norm _).symm)
  exact heq ⟨inside w hw', hw⟩

end ERHalfplane

theorem Conjectures.Bsd.ClosureErContinuedGlue : (by
  classical
  exact
    ∀ (E : WeierstrassCurve ℚ) (S : Set Nat.Primes) (bad D pitch : ℂ → ℂ),
        let lf : ℂ → Nat.Primes → ℂ := fun s p =>
          (letI : Fact p.val.Prime := ⟨p.property⟩
           ((E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)).eval₂
              (Int.castRingHom ℂ) ((p.val : ℂ) ^ (-s)))⁻¹
        Sᶜ.Finite →
        (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ bad s ∧ bad s ≠ 0) →
        (∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ pitch s) →
        (∀ s : ℂ, 1/2 < s.re → HasDerivAt D (-pitch s) s) →
        (∀ s : ℂ, 1/2 < s.re → HasProd (lf (1+s)) (bad (1+s) * Complex.exp (D s))) →
        ∃ L : ℂ → ℂ, (∀ s : ℂ, 3/2 < s.re → HasProd (lf s) (L s)) ∧
          (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s) ∧
          (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
          ∀ s : ℂ, 0 < s.re → logDeriv L (1+s) = logDeriv bad (1+s) - pitch s) := by
  intro E S bad D pitch lf _hS hbad hpitch hD hprod
  obtain ⟨G, hG1, hG⟩ := ERHalfplane.primitive (fun z => -pitch z)
    (fun z hz => (hpitch z hz).neg) (D 1)
  -- The supplied primitive and the extended primitive have the same
  -- derivative on the original half-plane and agree at the base point.
  have hGD : EqOn G D {s : ℂ | 1/2 < s.re} := by
    have ho : IsOpen {s : ℂ | 1/2 < s.re} := isOpen_lt continuous_const continuous_re
    have hc : Convex ℝ {s : ℂ | 1/2 < s.re} := convex_halfSpace_gt reCLM.isLinear _
    have dG (s : ℂ) (hs : s ∈ {s : ℂ | 1/2 < s.re}) : HasDerivAt G (-pitch s) s :=
      hG s (lt_trans (by norm_num : (0 : ℝ) < 1/2) hs)
    exact ho.eqOn_of_deriv_eq hc.isPreconnected
      (fun z hz => (dG z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (dG z hz).deriv.trans (hD z hz).deriv.symm)
      (show (1 : ℂ) ∈ {s : ℂ | 1/2 < s.re} by simp; norm_num) hG1
  let F := fun z : ℂ => Complex.exp (G (z - 1))
  have dF (z : ℂ) (hz : 1 < z.re) : HasDerivAt F (F z * (-pitch (z - 1))) z := by
    have h : 0 < (z - 1).re := by simpa using hz
    exact ((hG (z-1) h).comp_sub_const z 1).cexp
  refine ⟨bad * F, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h : 1 / 2 < (z - 1).re := by rw [sub_re,one_re]; linarith
    have e : (1 : ℂ) + (z - 1) = z := by ring
    have t := hprod (z - 1) h
    rw [e, ← hGD h] at t
    exact t
  · intro z hz
    exact (hbad z hz.le).1.differentiableAt.mul (dF z hz).differentiableAt
  · intro z hz
    exact mul_ne_zero (hbad z hz.le).2 (Complex.exp_ne_zero _)
  · intro s hs
    have h : 1 < (1 + s).re := by simpa using hs
    have hn : F (1+s) ≠ 0 := Complex.exp_ne_zero _
    rw [logDeriv_mul _ (hbad _ h.le).2 hn (hbad _ h.le).1.differentiableAt
      (dF _ h).differentiableAt, logDeriv_apply F, (dF _ h).deriv,
      mul_div_cancel_left₀ _ hn, add_sub_cancel_left, sub_eq_add_neg]
