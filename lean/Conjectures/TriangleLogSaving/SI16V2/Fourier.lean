import Conjectures.TriangleLogSaving.SI16V2.Basic

/- Two integrations by parts give a summable bound for a full row of the
Gram matrix. At the first frequency they give a bounded total error. -/
namespace Sixteen
open Finset MeasureTheory Real
open scoped ComplexConjugate
noncomputable section

def tone (t y : ℝ) := E (y*t)
def cost (w : ℝ → ℝ) := mass (fun y => |iteratedDeriv 2 w y|)
def weight (w : ℝ → ℝ) (n : ℕ) (u H : ℝ) := W (iteratedDeriv n w) u H

variable {w : ℝ → ℝ} {H : ℝ}

lemma cost_nn (w : ℝ → ℝ) : 0 ≤ cost w := integral_nonneg fun _ => abs_nonneg _

lemma Window.wcont (hw : Window w) (n : ℕ) (u H : ℝ) :
    Continuous (weight w n u H) :=
  ((hw.smooth n).continuous_iteratedDeriv' n).comp (by fun_prop : Continuous (fun y => (y-u)/H))

lemma Window.wcompact (hw : Window w) (n : ℕ) (u : ℝ) (hH : 0 < H) :
    HasCompactSupport (weight w n u H) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := u) (b := u+H)) ?_
  intro y hy
  by_contra h
  apply hy
  apply SixteenModel.w_iteratedDeriv_eq_zero_of_not_mem hw.smooth hw.out
  intro hz
  have h1 := (lt_div_iff₀ hH).mp hz.1
  have h2 := (div_lt_iff₀ hH).mp hz.2
  exact h ⟨by linarith, by linarith⟩

lemma Window.ibp (hw : Window w) (n : ℕ) (u t : ℝ) (hH : 0 < H) :
    ‖T (weight w n u H) (tone t)‖ * |t| * H =
      ‖T (weight w (n+1) u H) (tone t)‖ := by
  let g := fun n y => (weight w n u H y : ℂ)
  let c := Complex.I * (t:ℂ)
  have hv (x : ℝ) : HasDerivAt (tone t) (tone t x * c) x := by
    have hd : HasDerivAt (fun y : ℝ => y*t) t x := by
      simpa only [one_mul] using (hasDerivAt_id' x).mul_const t
    exact (hd.ofReal_comp.const_mul Complex.I).cexp
  have hg (x : ℝ) : HasDerivAt (g n) (g (n+1) x * ((H:ℂ)⁻¹)) x := by
    have hd := (SixteenModel.iteratedDeriv_succ_hasDerivAt (n := n) (hw.smooth (n+1)) ((x-u)/H)).comp x
      (((hasDerivAt_id' x).sub_const u).div_const H)
    simpa only [Complex.ofReal_mul,one_div,Complex.ofReal_inv] using! hd.ofReal_comp
  have hi (k : ℕ) : Integrable (fun y => g k y * tone t y) :=
    ti (hw.wcont k u H) (hw.wcompact k u hH) (by unfold tone E; fun_prop)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := g n) (v := tone t) (u' := fun x => g (n+1) x * ((H:ℂ)⁻¹))
    (v' := fun x => tone t x * c) (fun x _ => hg x) (fun x _ => hv x)
    (by simpa only [Pi.mul_def,mul_assoc] using (hi n).mul_const c)
    (by simp only [Pi.mul_def,mul_right_comm (g (n+1) _) ((H:ℂ)⁻¹)]
        exact (hi (n+1)).mul_const _) (hi n)
  simp_rw [← mul_assoc,mul_right_comm (g (n+1) _) ((H:ℂ)⁻¹),integral_mul_const] at h
  have h' := congrArg norm h
  simp only [norm_mul,norm_neg,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hH,c,Complex.norm_I,one_mul] at h'
  exact (eq_div_iff hH.ne').mp (by rw [div_eq_mul_inv]; exact h')

lemma Window.decay (hw : Window w) (u t : ℝ) (hH : 0 < H) :
    ‖T (W w u H) (tone t)‖ * t^2 * H ≤ cost w := by
  have hn := norm_integral_le_integral_norm (μ := volume)
    (fun y => (weight w 2 u H y : ℂ) * tone t y)
  simp only [tone,norm_mul,en,mul_one,Complex.norm_real,Real.norm_eq_abs] at hn
  have he : ‖T (weight w 2 u H) (tone t)‖ ≤ H*cost w :=
    hn.trans_eq (SixteenModel.scaled_w_integral
      (w := fun y => |iteratedDeriv 2 w y|) (u := u) hH)
  rw [← hw.ibp 1 u t hH,← hw.ibp 0 u t hH] at he
  simp only [weight,iteratedDeriv_zero] at he
  apply le_of_mul_le_mul_left _ hH
  rw [← sq_abs]
  exact le_trans (le_of_eq (by ring)) he

def zetaTwo := ∑' n : ℕ, 1/(n:ℝ)^2

lemma zetaTwo_nn : 0 ≤ zetaTwo := tsum_nonneg fun _ => by positivity

lemma row_half (J' : Finset ℕ) (d : ℕ → ℕ) (f : ℕ → ℝ) (A : ℝ)
    (ha : 0 ≤ A) (hinj : Set.InjOn d ↑J')
    (hb : ∀ n ∈ J', f n ≤ A*(1/(d n:ℝ)^2)) :
    ∑ n ∈ J', f n ≤ A*zetaTwo := by
  refine (sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum,← Finset.sum_image (f := fun i : ℕ => 1/(i:ℝ)^2) hinj]
  exact mul_le_mul_of_nonneg_left
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum _
      (fun _ _ => by positivity)) ha

lemma log_sep {j m K : ℕ} (hj : 1 ≤ j) (hjm : j < m) (hm : m ≤ K) :
    ((m-j:ℕ):ℝ) ≤ K * (log m - log j) := by
  have h1 : 0 < (j:ℝ) := by positivity
  have h2 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h3 : (j:ℝ) ≤ m := by exact_mod_cast hjm.le
  have he := log_le_sub_one_of_pos (div_pos h1 h2)
  rw [log_div h1.ne' h2.ne'] at he
  have hd := mul_le_mul_of_nonneg_left he h2.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h2.ne',mul_one] at hd
  rw [Nat.cast_sub hjm.le]
  exact le_trans (b := (m:ℝ)*(log m-log j)) (by linarith)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (sub_nonneg.mpr (log_le_log h1 h3)))

def entry (w : ℝ → ℝ) (u H : ℝ) (j m : ℕ) :=
  T (W w u H) (fun y => b j y * conj (b m y))

lemma entry_eq (w : ℝ → ℝ) (u H : ℝ) (j m : ℕ) :
    entry w u H j m = T (W w u H) (tone (log j-log m)) := by
  unfold entry tone b
  simp_rw [ec,← ea,mul_sub,sub_eq_add_neg]

lemma Window.entry_bd (hw : Window w) (u : ℝ) (hH : 0 < H)
    {j m K d : ℕ} (hd : 0 < d)
    (hs : (d:ℝ) ≤ (K:ℝ)*|log j-log m|) :
    ‖entry w u H j m‖ ≤ (cost w*(K:ℝ)^2/H)*(1/(d:ℝ)^2) := by
  rw [entry_eq,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2)
    (norm_nonneg (T (W w u H) (tone (log j-log m))))
  rw [mul_pow,sq_abs] at hh
  apply (le_div_iff₀ hH).mpr
  linarith only [mul_le_mul_of_nonneg_right hh hH.le,
    mul_le_mul_of_nonneg_right (hw.decay u (log j-log m) hH) (sq_nonneg (K:ℝ))]

end
end Sixteen
