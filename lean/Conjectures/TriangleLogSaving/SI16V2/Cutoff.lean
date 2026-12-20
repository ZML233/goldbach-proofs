import Conjectures.TriangleLogSaving.SI16V2.Dilation

/- A C² estimate for a sum of pieces. No regularity is needed for a piece
away from its cell because there the cutoff vanishes on a neighborhood. -/
namespace Sixteen
open Filter Real Finset
open scoped Topology
noncomputable section

structure Jet (f g : ℝ → ℝ) (t A : ℝ) : Prop where
  val : |f t| ≤ A
  first : HasDerivAt f (g t) t
  slope : |g t| ≤ A
  second : ∃ h : ℝ, HasDerivAt g h t ∧ |h| ≤ A

variable {f g p q : ℝ → ℝ} {t A B : ℝ}

lemma Jet.mul (hf : Jet f g t A) (hp : Jet p q t B) :
    Jet (fun x => f x*p x) (fun x => g x*p x+f x*q x) t (4*A*B) := by
  have ha := (abs_nonneg _).trans hf.val
  have hb := (abs_nonneg _).trans hp.val
  have h₁ := mul_le_mul hf.val hp.val (abs_nonneg _) ha
  have h₂ := mul_le_mul hf.slope hp.val (abs_nonneg _) ha
  have h₃ := mul_le_mul hf.val hp.slope (abs_nonneg _) ha
  obtain ⟨f₂,hf₂,hf'⟩ := hf.second
  obtain ⟨p₂,hp₂,hp'⟩ := hp.second
  refine ⟨?_,hf.first.fun_mul hp.first,?_,_,(hf₂.fun_mul hp.first).fun_add (hf.first.fun_mul hp₂),?_⟩
  · rw [abs_mul]
    linarith only [h₁,mul_nonneg ha hb]
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [h₂,h₃,mul_nonneg ha hb]
  · refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    simp only [abs_mul]
    linarith only [mul_le_mul hf' hp.val (abs_nonneg _) ha,
      mul_le_mul hf.slope hp.slope (abs_nonneg _) ha,mul_le_mul hf.val hp' (abs_nonneg _) ha]

lemma Jet.zero (ha : 0 ≤ A) (hf : ∀ᶠ x in 𝓝 t, f x = 0) (hg : ∀ᶠ x in 𝓝 t, g x = 0) :
    Jet f g t A := by
  refine ⟨by rw [hf.self_of_nhds,abs_zero]; exact ha,?_,
    by rw [hg.self_of_nhds,abs_zero]; exact ha,0,?_,by rwa [abs_zero]⟩
  · rw [hg.self_of_nhds]
    exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hf
  · exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hg

lemma Jet.affine (Q j : ℕ) (t : ℝ) (hf : Jet f g (slot Q j t) A) (hQ : 1 ≤ Q) :
    Jet (fun x => f (slot Q j x)) (fun x => g (slot Q j x)*Q) t (A*(Q:ℝ)^2) := by
  have hd : HasDerivAt (slot Q j) (Q:ℝ) t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (Q:ℝ)).sub_const (j:ℝ))
  have hq : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have ha := (abs_nonneg _).trans hf.val
  obtain ⟨s,hs,hs'⟩ := hf.second
  refine ⟨hf.val.trans (le_mul_of_one_le_right ha (by nlinarith)),hf.first.comp t hd,?_,
    _,(hs.comp t hd).mul_const (Q:ℝ),?_⟩
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Q)]
    exact mul_le_mul hf.slope (by nlinarith) (by positivity) ha
  · rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Q),mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right hs' (by positivity)

lemma Jet.lip (h : ∀ t, Jet f g t A) (x y : ℝ) : |g y - g x| ≤ A * |y-x| := by
  have hd (z) : DifferentiableAt ℝ g z := by
    obtain ⟨_,hd,_⟩ := (h z).second
    exact hd.differentiableAt
  have hb (z) : ‖deriv g z‖ ≤ A := by
    obtain ⟨_,hd,hb⟩ := (h z).second
    rw [hd.deriv,Real.norm_eq_abs]
    exact hb
  simpa only [Real.norm_eq_abs] using
    (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hd z) (fun z _ => hb z) (Set.mem_univ x) (Set.mem_univ y)

structure Cut (p q : ℝ → ℝ) (h M : ℝ) : Prop where
  pos : 0 < h
  size : 1 ≤ M
  eq : ∀ x, h ≤ x → x ≤ 1-h → p x = 1
  vanish : ∀ x, x ∉ Set.Ioo (0:ℝ) 1 → ∀ᶠ y in 𝓝 x, p y = 0 ∧ q y = 0
  jets : ∀ t, Jet p q t M

lemma make_cut {h : ℝ} (hh : 0 < h) (hh' : h < 1/2) :
    ∃ (p q : ℝ → ℝ) (M : ℝ), Cut p q h M := by
  let c : ContDiffBump (1/2:ℝ) := ⟨1/2-h,1/2-h/2,by linarith,by linarith⟩
  let p : ℝ → ℝ := c
  have hs (n : ℕ) : ContDiff ℝ n p := by
    simpa only [Nat.cast_ofNat] using! (c.contDiff (n := (n:ℕ∞)))
  have h₁ : Differentiable ℝ p := (hs 1).differentiable (by norm_num)
  have h₂ : Differentiable ℝ (deriv p) := by
    have h' : ContDiff ℝ 2 p := by simpa using hs 2
    exact h'.differentiable_deriv_two
  have h₃ : Continuous (deriv (deriv p)) := by
    have hc := (hs 2).continuous_iteratedDeriv' 2
    rwa [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one] at hc
  have hc : HasCompactSupport p := c.hasCompactSupport
  obtain ⟨M₁,hm₁⟩ := hc.deriv.exists_bound_of_continuous h₂.continuous
  obtain ⟨M₂,hm₂⟩ := hc.deriv.deriv.exists_bound_of_continuous h₃
  let M := max 1 (max M₁ M₂)
  refine ⟨p,deriv p,M,hh,le_max_left _ _,?_,?_,?_⟩
  · intro x hx hx'
    apply c.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
    change -(1/2-h) ≤ x-1/2 ∧ x-1/2 ≤ 1/2-h
    constructor <;> linarith
  · intro x hx
    have he : c.rOut < dist x (1/2:ℝ) := by
      rw [Real.dist_eq]
      change 1/2-h/2 < |x-1/2|
      by_contra! h'
      rw [abs_le] at h'
      exact hx ⟨by linarith,by linarith⟩
    have hev : p =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(continuousAt_id.dist (continuousAt_const (y := (1/2:ℝ)))).eventually
        (lt_mem_nhds he)] with y hy
      exact c.zero_of_le_dist (le_of_lt hy)
    filter_upwards [hev,hev.deriv] with y hy hd
    exact ⟨hy,by simpa using hd⟩
  · intro x
    refine ⟨?_,(h₁ x).hasDerivAt,?_,_,(h₂ x).hasDerivAt,?_⟩
    · rw [abs_of_nonneg (show 0 ≤ p x from c.nonneg)]
      exact c.le_one.trans (le_max_left _ _)
    · exact (hm₁ x).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hm₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))

end
end Sixteen
