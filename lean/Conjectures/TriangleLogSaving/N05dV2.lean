import Mathlib
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.IntervalSieve
import Conjectures.TriangleLogSaving.N04cV2.Sec012
import Conjectures.TriangleLogSaving.SN13.Part2
import Conjectures.TriangleLogSaving.SN1V2

namespace ND5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open TriangleLogSavingN04cV2

-- Retain the narrow band and phase bounds from N05b-v2.
abbrev SeqC := ℕ → ℂ

structure Band where
  N : ℕ
  X : ℝ
  L : ℝ
  η : ℝ
  A : ℝ
  B : ℝ
  Γ : Finset ℝ
  a : ℕ
  b : ℕ
  hN : 200 ≤ N
  hX : X = (N:ℝ)/2
  hL : L = log X
  hL4 : 4 ≤ L
  he : 0 < η
  he1 : η ≤ 1/4
  heX : 1 ≤ η*X
  hA : 10 ≤ A
  hLA : 12 ≤ log A
  hAB : A ≤ B
  hB : B ≤ √N
  hg : ∀ y, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y
  hcap : ((∑ y ∈ Γ, sn13ZnM y:ℕ):ℝ) ≤ √N/4
  hab : a ≤ b
  ha : X*(1-η) ≤ (a:ℝ)
  hb : (b:ℝ) ≤ X*(1+η)
  hI : Icc a b = (Icc 1 N).filter fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η)

def Band.I (p : Band) := Icc p.a p.b

variable {p : Band}
theorem Band.pos (p : Band) : 0 < (p.N:ℝ) := by have := p.hN; positivity
theorem Band.x (p : Band) : 4 ≤ p.X := by
  rw [p.hX]; linarith [show (200:ℝ) ≤ p.N by exact_mod_cast p.hN]
theorem Band.logs (p : Band) : 4 ≤ log p.N := by
  have := p.x
  exact (p.hL4.trans_eq p.hL).trans (log_le_log (by linarith) (by linarith [p.hX]))
theorem Band.inside (p : Band) {n : ℕ} (hn : n ∈ p.I) :
    p.X*(1-p.η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ p.X*(1+p.η) := by
  rw [Band.I,p.hI] at hn
  exact (mem_filter.mp hn).2


def u (p : Band) (n : ℕ) := log ((n:ℝ)/p.X)

theorem Band.lower (p : Band) {n : ℕ} (hn : n ∈ p.I) : (p.N:ℝ)/4 ≤ n := by
  nlinarith [p.hX,p.x,p.he1,(p.inside hn).1]

theorem Band.width (p : Band) : (p.b:ℝ)-p.a ≤ p.N*p.η := by
  linarith [p.hb,p.ha,congrArg (fun t => t*p.η) p.hX]

theorem u_eq {n : ℕ} (h : n ∈ p.I) : u p n = log n - p.L := by
  have hx := p.x
  rw [u, log_div (by linarith [p.lower h,p.pos]) (by linarith),p.hL]

theorem u_bd {n : ℕ} (h : n ∈ p.I) : |u p n| ≤ 2*p.η := by
  obtain ⟨ha,hb⟩ := p.inside h
  have hx : 0 < p.X := by linarith [p.x]
  let x := (n:ℝ)/p.X
  have h1 : 1-p.η ≤ x := (le_div_iff₀ hx).mpr (by linarith)
  have h2 : x ≤ 1+p.η := (div_le_iff₀ hx).mpr (by linarith)
  have h3 : 0 < x := by linarith [p.he1]
  have h4 := log_le_sub_one_of_pos (inv_pos.mpr h3)
  rw [log_inv] at h4
  have h5 : x⁻¹ ≤ 1 + 2*p.η := by
    rw [inv_le_iff_one_le_mul₀ h3]
    nlinarith [p.he,p.he1]
  change |log x| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith [p.he,log_le_sub_one_of_pos h3]⟩

theorem u_diff {j : ℕ} (h : j ∈ Ico p.a p.b) : |u p j - u p (j+1)| ≤ 4/p.N := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp h
  have h1 : j ∈ p.I := mem_Icc.mpr ⟨ha,hb.le⟩
  have h2 : j+1 ∈ p.I := mem_Icc.mpr ⟨by omega,hb⟩
  have hn := p.pos
  have hj : 0 < (j:ℝ) := by linarith [p.lower h1]
  rw [u_eq h1,u_eq h2,sub_sub_sub_cancel_right,Nat.cast_add,Nat.cast_one,
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (log_le_log hj (by linarith))),
    ← log_div (by positivity) hj.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [div_sub_one hj.ne', add_sub_cancel_left, div_le_div_iff₀ hj hn]
  linarith [p.lower h1]

theorem pi_rate (p : Band) : |π / p.L| ≤ 1 := by
  have hl : 0 < p.L := by linarith [p.hL4]
  rw [abs_of_pos (by positivity),div_le_iff₀ hl]
  linarith [pi_lt_four,p.hL4]


theorem sinc_int (z : ℝ) : sinc z = ∫ x in (0:ℝ)..1, cos (x*z) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [intervalIntegral.integral_comp_mul_right cos hz,integral_cos,sinc_of_ne_zero hz]
  simp [div_eq_mul_inv,mul_comm]

theorem sinc_lip (x y : ℝ) : |sinc x-sinc y| ≤ |x-y| := by
  rw [sinc_int,sinc_int, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |x-y|) ?_).trans_eq (by simp)
  intro r hr
  rw [Set.uIoc_of_le zero_le_one] at hr
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_pos hr.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hr.2


lemma Band.nlarge (p : Band) : (200:ℝ) ≤ p.N := by exact_mod_cast p.hN
lemma Band.nhi (p : Band) {n : ℕ} (hn : n ∈ p.I) : n ≤ p.N :=
  (mem_Icc.mp (mem_filter.mp (p.hI ▸ (show n ∈ Icc p.a p.b from hn) :
    n ∈ (Icc 1 p.N).filter fun n : ℕ => p.X*(1-p.η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ p.X*(1+p.η))).1).2

lemma Band.npos (p : Band) {n : ℕ} (hn : n ∈ p.I) : (0:ℝ) < n := by
  linarith [p.lower hn,p.pos]
lemma Band.sqrt (p : Band) : 1 ≤ √p.N :=
  by rw [Real.le_sqrt (by norm_num) (by positivity)];linarith [p.nlarge]

lemma u_mono (p : Band) : MonotoneOn (u p) (p.I : Set ℕ) := by
  intro j hj k hk hjk
  rw [u_eq hj,u_eq hk]
  linarith [log_le_log (p.npos hj) (Nat.cast_le.mpr hjk : (j:ℝ) ≤ k)]

def z (n : ℕ) := ((vonMangoldt n-1:ℝ):ℂ)
def tap (p : Band) (n : ℕ) := sinc (π*u p n/p.L)
def atom (p : Band) (y : ℝ) (n : ℕ) := sn13E (y*u p n)/(√n:ℂ)
def Z (p : Band) (n : ℕ) := ∑ y ∈ p.Γ, (znM y:ℂ)*sn13E (y*u p n)
def φ (p : Band) (n : ℕ) := (tap p n:ℂ)*(-Z p n/(√n:ℂ))
def cut (j : ℕ) (f : SeqC) (n : ℕ) := if n ≤ j then f n else 0
def test (p : Band) (c f : SeqC) := ∑ n ∈ p.I, c n * f n
def Test (p : Band) (c : SeqC) (R : ℝ) :=
  ∀ y ∈ Set.Icc p.A p.B, ∀ j : ℕ, ‖test p c (cut j (atom p y))‖ ≤ R
def Cost (p : Band) (f : SeqC) (K : ℝ) := ∀ (c : SeqC) (R : ℝ), 0 ≤ R →
  Test p c R → ‖test p c f‖ ≤ K*R
def wt (c : SeqC) (h : ℕ → ℝ) (n : ℕ) := c n*(h n:ℂ)
def size (p : Band) (h : ℕ → ℝ) :=
  |h p.b| + ∑ j ∈ Ico p.a p.b, |h j-h (j+1)|

variable {c : SeqC} {R : ℝ}

lemma Test.atom_bd (h : Test p c R) {y : ℝ} (hy : y ∈ Set.Icc p.A p.B) :
    ‖test p c (atom p y)‖ ≤ R := by
  convert h y hy p.b using 2
  exact sum_congr rfl fun n hn => by simp [cut,(mem_Icc.mp hn).2]

lemma Test.weight (h : Test p c R) (hr : 0 ≤ R) {v : ℕ → ℝ} {K : ℝ}
    (hv : size p v ≤ K) : Test p (wt c v) (K*R) := by
  intro y hy j
  let f := atom p y
  have he : test p (wt c v) (cut j f) = (v p.b:ℂ)*test p c (cut j f) +
      ∑ i ∈ Ico p.a p.b, ((v i-v (i+1):ℝ):ℂ)*test p c (cut (min j i) f) := by
    unfold test
    simp only [Finset.mul_sum]
    rw [sum_comm (s := Ico p.a p.b),← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨ha,hb⟩ := mem_Icc.mp hn
    by_cases hj : n ≤ j
    · have hh : (Ico p.a p.b).filter (fun i => n ≤ i) = Ico n p.b := by
        ext; simp only [mem_filter,mem_Ico];omega
      simp only [cut,le_min_iff,hj,true_and,ite_true, mul_ite,mul_zero,← sum_filter,hh,← Finset.sum_mul,
        wt]
      have ht := sum_Ico_sub v hb
      rw [sum_sub_distrib] at ht
      rw [← Complex.ofReal_sum, sum_sub_distrib, ← neg_sub (∑ x ∈ Ico n p.b, v (x+1)), ht]
      push_cast
      ring
    simp [cut,le_min_iff,hj]
  change ‖test p (wt c v) (cut j f)‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hv hr))
  rw [size,add_mul,Finset.sum_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine add_le_add (mul_le_mul_of_nonneg_left (h y hy j) (abs_nonneg _))
    ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h y hy _) (abs_nonneg _)

end
end ND5

namespace ND5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open TriangleLogSavingN04cV2

-- Integration by parts following the density calculation in N04cV2.Sec4A,
-- for general functions of height with a bounded primitive.
lemma density_bound {A B P : ℝ} {N : ℕ} (ha : 10 ≤ A) (hab : A ≤ B) (hbN : B ≤ N)
    {v g : ℝ → ℂ} (hv : ∀ t : ℝ, HasDerivAt v (g t) t) (hg : Continuous g)
    (hp : 0 ≤ P) (hm : ∀ t ∈ Set.Icc A B, ‖v t‖ ≤ P) :
    ‖∫ y in A..B, g y * (znD y:ℂ)‖ ≤ 3*log N*P := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  let u (y : ℝ) : ℂ := (znD y : ℂ)
  let u' (y : ℝ) : ℂ := ((1 / (2 * Real.pi * y) : ℝ) : ℂ)
  have hu : ∀ y ∈ Set.uIcc A B, HasDerivAt u (u' y) y := fun y hy => by
    rw [Set.uIcc_of_le hab] at hy
    have hy0 : 0 < y := hA0.trans_le hy.1
    have hd := (((hasDerivAt_id y).div_const (2 * Real.pi)).log (div_ne_zero hy0.ne' (by positivity))).div_const (2 * Real.pi)
    refine (hd.congr_deriv ?_).ofReal_comp
    simp only [id_eq]; field_simp [hy0.ne', Real.pi_ne_zero]
  have hu'c : ContinuousOn u' (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hab]
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div (continuousOn_const.mul (continuousOn_id (s := Set.Icc A B))) fun y hy =>
        mul_ne_zero (by linarith [Real.pi_pos] : (2 * Real.pi : ℝ) ≠ 0) (hA0.trans_le hy.1).ne')
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun t _ => hv t)
    hu'c.intervalIntegrable (hg.intervalIntegrable A B)
  have he : (∫ y in A..B, g y * (znD y:ℂ)) = ∫ y in A..B, u y * g y :=
    intervalIntegral.integral_congr fun _ _ => mul_comm _ _
  have hD_bd {y : ℝ} (hyA : A ≤ y) (hyB : y ≤ B) : |znD y| ≤ Real.log N / (2 * Real.pi) := by
    have hD0 : 0 ≤ znD y := by
      unfold znD
      exact div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four])) (by positivity)
    rw [abs_of_nonneg hD0]; unfold znD
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact Real.log_le_log (div_pos (by linarith) (by positivity))
      ((div_le_self (by linarith) (by linarith [Real.pi_gt_three])).trans (hyB.trans hbN))
  have hu_bd (y : ℝ) (hy : y ∈ Set.Icc A B) : ‖u y * v y‖ ≤ log N*P := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul ((hD_bd hy.1 hy.2).trans (div_le_self hl0 (by linarith [pi_gt_three])))
      (hm y hy) (norm_nonneg _) hl0
  have hi : ‖∫ y in A..B, u' y * v y‖ ≤ log N*P := by
    have hle : ∀ y ∈ Set.Icc A B, ‖u' y * v y‖ ≤ P * y⁻¹ := fun y hy => by
      have hy0 : 0 < y := hA0.trans_le hy.1
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
      refine mul_le_mul (hm y hy) ?_ (abs_nonneg _) hp
      rw [abs_of_pos (by positivity),← one_div]
      exact one_div_le_one_div_of_le hy0 (by nlinarith [pi_gt_three])
    have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
    have hint_uv : IntervalIntegrable (fun y => ‖u' y * v y‖) volume A B := (hu'c.mul hvc.continuousOn).norm.intervalIntegrable
    have hcont_inv : ContinuousOn (fun y : ℝ => y⁻¹) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hab]
      exact (continuousOn_id (s := Set.Icc A B)).inv₀ fun y hy => (hA0.trans_le hy.1).ne'
    have hlog_int : ∫ y in A..B, y⁻¹ = Real.log (B / A) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log) (f' := fun y => y⁻¹)
        (fun y hy => by rw [Set.uIcc_of_le hab] at hy; exact Real.hasDerivAt_log (hA0.trans_le hy.1).ne')
        hcont_inv.intervalIntegrable, Real.log_div hB0.ne' hA0.ne']
    have hinv_int : IntervalIntegrable (fun y : ℝ => P * y⁻¹) volume A B :=
      (hcont_inv.const_mul _).intervalIntegrable
    have h1 := (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab hint_uv hinv_int hle)
    rw [intervalIntegral.integral_const_mul, hlog_int] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) ((div_le_self hB0.le (by linarith)).trans hbN)) hp).trans_eq (mul_comm _ _))
  rw [he,hh]
  refine (norm_sub_le _ _).trans ?_
  linarith [hu_bd B ⟨hab,le_rfl⟩,hu_bd A ⟨le_rfl,hab⟩, norm_sub_le (u B*v B) (u A*v A)]

theorem height (zc : znZ) (rh : RiemannHypothesis) (p : Band)
    {g d v : ℝ → ℂ} (hg : ∀ t : ℝ, HasDerivAt g (d t) t) (hd : Continuous d)
    (hv : ∀ t : ℝ, HasDerivAt v (g t) t)
    {R D P : ℝ} (hr : 0 ≤ R) (hd0 : 0 ≤ D) (hp : 0 ≤ P)
    (h1 : ‖g p.B‖ ≤ R) (h2 : ∀ t ∈ Set.Icc p.A p.B, ‖d t‖ ≤ D)
    (h3 : ∀ t ∈ Set.Icc p.A p.B, ‖v t‖ ≤ P) :
    ‖∑ y ∈ p.Γ, (znM y:ℂ)*g y‖ ≤ 30*log p.N*(R + D*√p.N + P) := by
  have ha := p.hA
  have hab := p.hAB
  have hb : p.B ≤ p.N := p.hB.trans (sqrt_le_iff.mpr ⟨by positivity,by nlinarith [p.nlarge]⟩)
  have hl : 0 < log p.N := by linarith [p.logs]
  have he := abel_sum_eq (by linarith : 0 < p.A) hab
    (Γ := p.Γ) (fun y hy => ⟨((p.hg y).mp hy).1,((p.hg y).mp hy).2.1⟩)
    (fun t _ => hg t) hd.continuousOn
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have hE := errE_bound zc rh (by linarith : 3 ≤ p.A) hb p.hg
  have hm := density_bound ha hab hb hv hc hp h3
  have hd' : ‖∫ t in p.A..p.B, (errE p.Γ p.A t:ℂ)*d t‖ ≤ (30*log p.N*D)*√p.N := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=30*log p.N*D) ?_).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr hab)];linarith [p.hB]) (by positivity))
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have hti : t ∈ Set.Icc p.A p.B := ⟨ht.1.le,ht.2⟩
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hE t hti) (h2 t hti) (norm_nonneg _) (by positivity)
  have hb' : ‖(errE p.Γ p.A p.B:ℂ)*g p.B‖ ≤ 30*log p.N*R := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hE _ ⟨hab,le_rfl⟩) h1 (norm_nonneg _) (by positivity)
  rw [sub_eq_iff_eq_add.mp he]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add hb' hd')) hm).trans
    (by nlinarith))

end
end ND5

namespace ND5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open TriangleLogSavingN04cV2

variable {p : Band} {R w s : ℝ} {c : SeqC}

lemma size_mono {f : ℕ → ℝ} {M : ℝ} (hb : ∀ n ∈ p.I, |f n| ≤ M)
    (hm : MonotoneOn f (p.I : Set ℕ) ∨ AntitoneOn f (p.I : Set ℕ)) :
    size p f ≤ 3*M := by
  have h (j : ℕ) (hj : j ∈ Ico p.a p.b) : j ∈ p.I ∧ j+1 ∈ p.I := by
    simp only [Band.I,mem_Icc,mem_Ico] at *
    omega
  have ha := hb p.a (mem_Icc.mpr ⟨le_rfl,p.hab⟩)
  have hu := hb p.b (mem_Icc.mpr ⟨p.hab,le_rfl⟩)
  have he := sum_Ico_sub f p.hab
  rw [sum_sub_distrib] at he
  unfold size
  rcases hm with h₁|h₂
  · rw [sum_congr rfl (g := fun j => f (j+1)-f j) (fun j hj => by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (h₁ (h j hj).1 (h j hj).2 (by omega)))]),
      sum_sub_distrib]
    linarith [(abs_le.mp ha).1,(abs_le.mp hu).2]
  rw [sum_congr rfl (g := fun j => f j-f (j+1)) (fun j hj =>
    abs_of_nonneg (sub_nonneg.mpr (h₂ (h j hj).1 (h j hj).2 (by omega)))),sum_sub_distrib]
  linarith [(abs_le.mp ha).2,(abs_le.mp hu).1]

lemma size_tap (p : Band) : size p (tap p) ≤ 2 := by
  have hn := p.pos
  have hf (j : ℕ) (hj : j ∈ Ico p.a p.b) : |tap p j-tap p (j+1)| ≤ 4/p.N := by
    unfold tap
    refine (sinc_lip _ _).trans ?_
    rw [mul_div_right_comm,mul_div_right_comm π,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pi_rate p)).trans (u_diff hj)
  unfold size tap
  refine (add_le_add (abs_sinc_le_one _) (sum_le_card_nsmul _ _ _ hf)).trans ?_
  rw [nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub p.hab]
  have h := mul_le_mul_of_nonneg_right p.width (by positivity : (0:ℝ) ≤ 4/p.N)
  rw [show p.N*p.η*(4/p.N:ℝ)=4*p.η by field_simp] at h
  linarith [p.he1]

def far (p : Band) (s w : ℝ) (n : ℕ) : ℝ := if w ≤ s*u p n then 1 else 0
def recip (p : Band) (s w : ℝ) (n : ℕ) := 1/max w (s*u p n)

lemma ord (p : Band) (hs : s = 1 ∨ s = -1) :
    MonotoneOn (fun n => s*u p n) (p.I : Set ℕ) ∨
    AntitoneOn (fun n => s*u p n) (p.I : Set ℕ) := by
  rcases hs with rfl|rfl
  · left; simpa using u_mono p
  right; simpa using (u_mono p).neg

lemma size_far (p : Band) (w : ℝ) (hs : s = 1 ∨ s = -1) : size p (far p s w) ≤ 3 := by
  rw [show (3:ℝ) = 3*1 by ring]
  apply size_mono
  · intro n _
    unfold far; split <;> norm_num
  have h {i j : ℕ} (h : s*u p i ≤ s*u p j) : far p s w i ≤ far p s w j := by
    unfold far;split_ifs <;> linarith
  exact (ord p hs).imp (fun hm _ hi _ hj hij => h (hm hi hj hij))
    (fun hm _ hi _ hj hij => h (hm hi hj hij))

lemma size_recip (p : Band) (hw : 0 < w) (hs : s = 1 ∨ s = -1) :
    size p (recip p s w) ≤ 3*(1/w) := by
  apply size_mono
  · intro n _
    unfold recip
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hw (le_max_left _ _)
  have h {i j : ℕ} (h : s*u p i ≤ s*u p j) : recip p s w j ≤ recip p s w i :=
    one_div_le_one_div_of_le (by positivity) (max_le_max le_rfl h)
  exact (ord p hs).symm.imp (fun hm _ hi _ hj hij => h (hm hi hj hij))
    (fun hm _ hi _ hj hij => h (hm hi hj hij))

lemma test_sum (p : Band) (c : SeqC) :
    test p c (φ p) = -(∑ y ∈ p.Γ, (znM y:ℂ)*test p (wt c (tap p)) (atom p y)) := by
  simp only [test,φ,Z,wt,atom,Finset.mul_sum]
  rw [sum_comm (s := p.Γ),← sum_neg_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_neg_distrib,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,← sum_neg_distrib]
  exact sum_congr rfl fun y _ => by ring

lemma phi_cost (p : Band) : Cost p (φ p) (2*√p.N) := by
  intro c R hr ht
  rw [test_sum,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hm : (∑ y ∈ p.Γ, (znM y:ℝ)) ≤ √p.N/4 := by
    simpa [znM,sn13ZnM] using p.hcap
  calc
    _ ≤ ∑ y ∈ p.Γ, (znM y:ℝ)*(2*R) := by
      refine sum_le_sum fun y hy => ?_
      rw [norm_mul,Complex.norm_natCast]
      obtain ⟨h1,h2,_⟩ := (p.hg y).mp hy
      exact mul_le_mul_of_nonneg_left ((ht.weight hr (size_tap p)).atom_bd ⟨h1.le,h2⟩) (by positivity)
    _ ≤ _ := by rw [← Finset.sum_mul];nlinarith [sqrt_nonneg (p.N:ℝ)]
end
end ND5

namespace ND5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open TriangleLogSavingN04cV2

open Complex (I)
variable {p : Band} {c : SeqC} {w s R : ℝ}

lemma phase_der (x y : ℝ) :
    HasDerivAt (fun t => sn13E (t*x)) (I*(x:ℂ)*sn13E (y*x)) y := by
  have hd := (((hasDerivAt_id y).mul_const x).ofReal_comp.const_mul I).cexp
  exact hd.congr_deriv (by simp [sn13E]; ring)

def run (p : Band) (c : SeqC) (t : ℝ) := test p c (atom p t)
lemma run_der (p : Band) (c : SeqC) (t : ℝ) :
    HasDerivAt (run p c) (I * run p (wt c (u p)) t) t := by
  unfold run test atom wt
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun n _ => ?_
  refine (((phase_der (u p n) t).div_const (√n:ℂ)).const_mul _).congr_deriv ?_
  ring
lemma run_cont (p : Band) (c : SeqC) : Continuous (run p c) :=
  continuous_iff_continuousAt.mpr fun t => (run_der p c t).continuousAt

lemma primitive (hs : s = 1 ∨ s = -1) (hw : 0 < w)
    (hz : ∀ n, s*u p n < w → c n = 0) (t : ℝ) :
    HasDerivAt (fun x => (-I*(s:ℂ))*run p (wt c (recip p s w)) x) (run p c t) t := by
  refine ((run_der p (wt c (recip p s w)) t).const_mul (-I*(s:ℂ))).congr_deriv ?_
  unfold run test wt
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rcases lt_or_ge (s*u p n) w with h|h
  · simp [hz n h]
  have he : ((s*u p n:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw.trans_le h).ne'
  rw [recip,max_eq_right h,Complex.ofReal_div,Complex.ofReal_one]
  generalize atom p t n = x
  field_simp
  push_cast
  ring_nf
  simp [Complex.I_sq]
  <;> ring

def wing (p : Band) (s w : ℝ) (n : ℕ) := (far p s w n:ℂ)*φ p n
def outerCost (p : Band) (w : ℝ) :=
  30*log p.N*(6+36*p.η*√p.N+18*(1/w))

lemma wing_cost (zc : znZ) (rh : RiemannHypothesis) (p : Band)
    (hw : 0 < w) (hs : s = 1 ∨ s = -1) : Cost p (wing p s w) (outerCost p w) := by
  intro c R hr ht
  let b := wt (wt c (far p s w)) (tap p)
  have hb : Test p b (6*R) := by
    rw [show 6*R=2*(3*R) by ring]
    exact (ht.weight hr (size_far p w hs)).weight (by positivity) (size_tap p)
  have hz (n : ℕ) (h : s*u p n < w) : b n = 0 := by simp [b,wt,far,not_le.mpr h]
  have hu : size p (u p) ≤ 6*p.η :=
    (size_mono (p:=p) (M:=2*p.η) (fun n hn => u_bd hn) (Or.inl (u_mono p))).trans_eq (by ring)
  have he := p.he
  have h1 := hb.atom_bd (y:=p.B) ⟨p.hAB,le_rfl⟩
  have h2 (t : ℝ) (ht : t ∈ Set.Icc p.A p.B) :
      ‖I*run p (wt b (u p)) t‖ ≤ 36*p.η*R := by
    rw [norm_mul,Complex.norm_I,one_mul]
    exact ((hb.weight (by positivity) hu).atom_bd ht).trans_eq (by ring)
  have h3 (t : ℝ) (ht : t ∈ Set.Icc p.A p.B) :
      ‖-I*(s:ℂ)*run p (wt b (recip p s w)) t‖ ≤ 18*(1/w)*R := by
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      show |s| = 1 by rcases hs with rfl|rfl <;> norm_num, one_mul,one_mul]
    exact ((hb.weight (by positivity) (size_recip p hw hs)).atom_bd ht).trans_eq (by ring)
  have h := height zc rh p (run_der p b) (continuous_const.mul (run_cont p _))
    (primitive hs hw hz) (by positivity : 0 ≤ 6*R) (by positivity : 0 ≤ 36*p.η*R)
    (by positivity : 0 ≤ 18*(1/w)*R) h1 h2 h3
  have eq : test p c (wing p s w) = test p (wt c (far p s w)) (φ p) :=
    sum_congr rfl fun n _ => by simp [wt,wing,mul_assoc]
  rw [eq,test_sum,norm_neg]
  exact h.trans_eq (by unfold outerCost;ring)
end
end ND5

namespace ND5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open TriangleLogSavingN04cV2

variable {p : Band} {C : ℝ}

def T (p : Band) (f g : SeqC) :=
  ∑ n ∈ p.I, ∑ m ∈ p.I, if n+m ≤ p.N then z n*f n*(z m*g m) else 0
def col (p : Band) (g : SeqC) (n : ℕ) :=
  ∑ m ∈ p.I, if n+m ≤ p.N then z n*(z m*g m) else 0

lemma col_eq (p : Band) (f g : SeqC) : test p (col p g) f = T p f g := by
  refine sum_congr rfl fun n _ => ?_
  rw [col,Finset.sum_mul]
  exact sum_congr rfl fun m _ => by split <;> ring

lemma comm (p : Band) (f g : SeqC) : T p f g = T p g f := by
  unfold T
  rw [sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by rw [add_comm, mul_comm (z m*f m)]

lemma T_sub (p : Band) (f g k : SeqC) : T p (f-g) k = T p f k - T p g k := by
  simp only [← col_eq,test,Pi.sub_apply,mul_sub,sum_sub_distrib]

def budget (p : Band) (C : ℝ) := C*log p.N^9

lemma cut_energy (hc : 0 < C) (ht : sn13SN10Hyp C) {y : ℝ} (hy : y ∈ Set.Icc p.A p.B) (j : ℕ) :
    (∫ r in sn13I, ‖sn13Z p.I (fun n => z n * cut j (atom p y) n) r‖^2 * sn13W p.X r)
      ≤ budget p C := by
  let b := min j p.b
  have hx : 0 < p.X := by linarith [p.x]
  have heq (r : ℝ) :
      ‖sn13Z p.I (fun n => z n * cut j (atom p y) n) r‖^2 * sn13W p.X r =
      (‖∑ n ∈ Icc p.a b, z n * sn13P y ((n:ℝ)/p.X) * (√(p.X/n):ℂ) * sn13Er n r‖^2 *
        sn13W p.X r) / p.X := by
    have eq : (∑ n ∈ Icc p.a b, z n * sn13P y ((n:ℝ)/p.X) * (√(p.X/n):ℂ) * sn13Er n r) =
        (√p.X:ℂ)*sn13Z p.I (fun n => z n * cut j (atom p y) n) r := by
      have hi : Icc p.a b = p.I.filter (fun n => n ≤ j) := by
        ext n;simp only [b,Band.I,mem_Icc,mem_filter,le_min_iff];tauto
      rw [hi,sum_filter,sn13Z,Finset.mul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [sqrt_div hx.le,Complex.ofReal_div,cut,atom]
      split
      · change z n * sn13E (y*u p n) * _ * _ = _
        ring
      ring
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
      mul_pow,sq_sqrt hx.le]
    field_simp
  simp_rw [heq]
  rw [integral_div]
  have hl := p.logs
  by_cases h : p.a ≤ b
  · have ha : p.X/2 ≤ p.a := by linarith [p.lower (n:=p.a) (mem_Icc.mpr ⟨le_rfl,p.hab⟩),p.hX]
    have hb : (b:ℝ) ≤ 2*p.X := by
      have hbN := p.nhi (n:=b) (mem_Icc.mpr ⟨h,min_le_right _ _⟩)
      rw [p.hX];push_cast;linarith [(Nat.cast_le.mpr hbN : (b:ℝ) ≤ p.N)]
    have hy' : |y| ≤ 3*√p.X := by
      rw [abs_of_pos (by linarith [hy.1,p.hA])]
      exact (hy.2.trans p.hB).trans (sqrt_le_iff.mpr ⟨by positivity,
        by rw [mul_pow,sq_sqrt hx.le];linarith [p.hX]⟩)
    rw [div_le_iff₀ hx]
    refine (ht p.X y p.a b p.x ha h hb hy').trans ?_
    unfold budget
    rw [mul_right_comm C (log p.N^9)]
    have hx' : 1 < p.X := by linarith [p.x]
    have := log_pos hx'
    gcongr
    linarith [p.hX]
  simp only [Icc_eq_empty_of_lt (not_le.mp h),sum_empty,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_mul,integral_zero,zero_div]
  unfold budget;positivity

-- Adapted from sn13D_le_of_energy to arbitrary centered coefficients.
lemma energy_pair {X E₁ E₂ : ℝ} {N : ℕ} (hN : 200 ≤ N) (hX : X = (N:ℝ)/2)
    (I : Finset ℕ) (g₁ g₂ : SeqC) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂)
    (hf₁ : (∫ r in sn13I, ‖sn13Z I g₁ r‖ ^ 2 * sn13W X r) ≤ E₁ ^ 2)
    (hf₂ : (∫ r in sn13I, ‖sn13Z I g₂ r‖ ^ 2 * sn13W X r) ≤ E₂ ^ 2) :
    ‖∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then g₁ n*g₂ m else 0‖ ≤ 3*E₁*E₂ := by
  have hXp : 4 ≤ X := by linarith [show (200 : ℝ) ≤ N by exact_mod_cast hN]
  rw [← sn13Triple]
  have hfloor : ⌊2 * X⌋₊ + 1 = N + 1 := by
    have : 2 * X = (N : ℝ) := by rw [hX]; ring
    rw [this, Nat.floor_natCast]
  let T : ℝ → ℂ := fun r => sn13Z I g₁ r * sn13Z I g₂ r * star (sn13K (N + 1) r)
  have hiT : IntegrableOn T sn13I :=
    (((sn13Zc I g₁).mul (sn13Zc I g₂)).mul (sn13Kc (N + 1)).star).continuousOn.integrableOn_Icc
  have hi1 : IntegrableOn (fun r => (3 / 2 : ℝ) * (E₂ / E₁) * (‖sn13Z I g₁ r‖ ^ 2 * sn13W X r)) sn13I :=
    (sn13Wint hXp (sn13Z I g₁) (sn13Zc I g₁)).const_mul _
  have hi2 : IntegrableOn (fun r => (3 / 2 : ℝ) * (E₁ / E₂) * (‖sn13Z I g₂ r‖ ^ 2 * sn13W X r)) sn13I :=
    (sn13Wint hXp (sn13Z I g₂) (sn13Zc I g₂)).const_mul _
  refine (norm_integral_le_integral_norm T).trans ?_
  refine (integral_mono_ae hiT.norm (hi1.add hi2) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (s := sn13I) measurableSet_Icc] with r hr
    have hK : ‖star (sn13K (N + 1) r)‖ ≤ 3 * sn13W X r := by
      rw [norm_star, ← hfloor]
      exact sn13KUpper hr hXp
    have ham : ‖sn13Z I g₁ r‖ * ‖sn13Z I g₂ r‖ ≤
        (1 / 2 : ℝ) * (E₂ / E₁) * ‖sn13Z I g₁ r‖ ^ 2 + (1 / 2 : ℝ) * (E₁ / E₂) * ‖sn13Z I g₂ r‖ ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (E₂ / E₁) * ‖sn13Z I g₁ r‖ - Real.sqrt (E₁ / E₂) * ‖sn13Z I g₂ r‖) ^ 2 :=
        sq_nonneg _
      have h1 : Real.sqrt (E₂ / E₁) ^ 2 = E₂ / E₁ := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (E₁ / E₂) ^ 2 = E₁ / E₂ := Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (E₂ / E₁) * Real.sqrt (E₁ / E₂) = 1 := by
        rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hE₁.ne', div_self hE₂.ne', Real.sqrt_one]
      have hsq' :
          Real.sqrt (E₂ / E₁) ^ 2 * ‖sn13Z I g₁ r‖ ^ 2 -
            2 * (Real.sqrt (E₂ / E₁) * Real.sqrt (E₁ / E₂)) * (‖sn13Z I g₁ r‖ * ‖sn13Z I g₂ r‖) +
            Real.sqrt (E₁ / E₂) ^ 2 * ‖sn13Z I g₂ r‖ ^ 2 ≥ 0 := by
        nlinarith [hsq]
      rw [h1, h2, h3] at hsq'
      linarith
    have hprod : ‖T r‖ ≤ (‖sn13Z I g₁ r‖ * ‖sn13Z I g₂ r‖) * (3 * sn13W X r) := by
      unfold T
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left hK (by positivity)
    refine hprod.trans ((mul_le_mul_of_nonneg_right ham (mul_nonneg (by norm_num) (sn13W0 hXp r).1)).trans_eq ?_)
    simp only [Pi.add_apply]
    ring
  simp only [Pi.add_apply]
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hf₁ (by positivity))
    (mul_le_mul_of_nonneg_left hf₂ (by positivity))).trans_eq ?_
  field_simp [hE₁.ne', hE₂.ne']
  ring





lemma pairing (hc : 0 < C) (ht : sn13SN10Hyp C) {f g : SeqC} {M K : ℝ}
    (_hm : 0 ≤ M) (hk : 0 ≤ K) (hf : Cost p f M) (hg : Cost p g K) :
    ‖T p f g‖ ≤ M*(K*(3*budget p C)) := by
  have hb : 0 < budget p C := by have := p.logs; unfold budget;positivity
  rw [← col_eq]
  apply hf _ _ (by positivity)
  intro y hy j
  rw [col_eq,comm,← col_eq]
  apply hg _ _ (by positivity)
  intro t ht' k
  rw [col_eq]
  have h₁ := cut_energy hc ht ht' k
  have h₂ := cut_energy hc ht hy j
  rw [← sq_sqrt hb.le] at h₁ h₂
  refine (energy_pair p.hN p.hX p.I _ _ (sqrt_pos.mpr hb) (sqrt_pos.mpr hb) h₁ h₂).trans_eq ?_
  rw [mul_assoc,mul_self_sqrt hb.le]
end
end ND5

namespace ND5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open TriangleLogSavingN04cV2

def Sieve (N : ℕ) (K : ℝ) := ∀ (J : Finset ℕ) (R : ℝ), √N ≤ R →
    (∀ n ∈ J, 1 ≤ n ∧ n ≤ N) →
    (∀ i ∈ J, ∀ j ∈ J, (j:ℝ)-i ≤ 2*R) →
    ∑ n ∈ J, ‖z n‖ ≤ K*R

theorem sieve_exists : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Sieve N K := by
  obtain ⟨L₀,h4,hBT⟩ := KcDev.IntervalSieve.brun_titchmarsh_1d
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨1010+|C|,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 100,
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop L₀]
    with N hN hL
  change (L₀:ℝ) ≤ √N at hL
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hl := log_pos hN1
  intro J R hR hJ hdiam
  have hr : 1 ≤ R := by linarith [show (4:ℝ) ≤ L₀ by exact_mod_cast h4]
  by_cases hj : J.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hj,sum_empty];positivity
  let a := J.min' hj
  let L := ⌈4*R⌉₊
  have hlo : 4*R ≤ L := Nat.le_ceil _
  have hhi : (L:ℝ) ≤ 5*R := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 4*R)).le.trans (by linarith)
  have hL₀ : L₀ ≤ L := by exact_mod_cast (show (L₀:ℝ) ≤ L by linarith)
  have hsub : J ⊆ Ico a (a+L) := by
    intro n hn
    have hn' := hdiam a (J.min'_mem hj) n hn
    exact mem_Ico.mpr ⟨J.min'_le n hn,by exact_mod_cast (by linarith : (n:ℝ) < a + (L:ℝ))⟩
  have hcard : (J.card:ℝ) ≤ 5*R := by
    have hc := card_le_card hsub
    rw [Nat.card_Ico,Nat.add_sub_cancel_left] at hc
    exact (Nat.cast_le.mpr hc).trans hhi
  have hp : (∑ n ∈ J.filter Nat.Prime, vonMangoldt n) ≤ 1000*R := by
    have hcount := hBT a L hL₀
    have hlog : log N ≤ 2*log L := by
      have hh := log_le_log (sqrt_pos.mpr (by linarith : (0:ℝ)<N)) (by linarith : √N ≤ (L:ℝ))
      rw [log_sqrt (by positivity)] at hh
      linarith
    have hlp : 0 < log L := by linarith
    have hc : ((J.filter Nat.Prime).card:ℝ) ≤ 100*L/log L :=
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hsub))).trans hcount
    calc
      _ ≤ ∑ _n ∈ J.filter Nat.Prime, log N := by
        refine sum_le_sum fun n hn => vonMangoldt_le_log.trans ?_
        obtain ⟨h1,h2⟩ := hJ n (mem_filter.mp hn).1
        exact log_le_log (by positivity) (by exact_mod_cast h2)
      _ = ((J.filter Nat.Prime).card:ℝ)*log N := by simp
      _ ≤ 100*L/log L * (2*log L) := mul_le_mul hc hlog hl.le (by positivity)
      _ = 200*L := by field_simp;ring
      _ ≤ _ := by linarith
  have hnp : (∑ n ∈ J.filter (fun n => ¬ n.Prime), vonMangoldt n) ≤ |C| * R := by
    have hh := hC N
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at hh
    refine le_trans ?_ (hh.trans (mul_le_mul (le_abs_self _) hR (sqrt_nonneg _) (abs_nonneg _)))
    refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ?_) (fun _ _ _ => vonMangoldt_nonneg)
    intro n hn
    exact mem_Ioc.mpr (hJ n hn)
  have hh := sum_filter_add_sum_filter_not J Nat.Prime (fun n => vonMangoldt n)
  calc
    _ ≤ ∑ n ∈ J, (vonMangoldt n + 1) := by
      refine sum_le_sum fun n _ => ?_
      rw [z,Complex.norm_real,Real.norm_eq_abs]
      simpa [abs_of_nonneg vonMangoldt_nonneg] using abs_sub (vonMangoldt n) 1
    _ ≤ _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one];linarith
end
end ND5

namespace ND5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open TriangleLogSavingN04cV2

open Complex (I)
variable {p : Band} {n : ℕ}

def dist (p : Band) (n : ℕ) := √p.N * |u p n|
lemma sqrt_lb (hn : n ∈ p.I) : √p.N ≤ 2*√n := by
  exact sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow,sq_sqrt (by positivity)];linarith [p.lower hn]⟩
lemma phi_bound (hn : n ∈ p.I) : ‖φ p n‖ ≤ ‖Z p n‖/√n := by
  rw [φ,norm_mul,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_of_le_one_left (by positivity) (abs_sinc_le_one _)
lemma phi_one (hn : n ∈ p.I) : ‖φ p n‖ ≤ 1 := by
  refine (phi_bound hn).trans ((div_le_one (sqrt_pos.mpr (p.npos hn))).mpr ?_)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_natCast,sn13En,mul_one]
  have hc : (∑ y ∈ p.Γ, (znM y:ℝ)) ≤ √p.N/4 := by simpa [sn13ZnM,znM] using p.hcap
  linarith [sqrt_lb hn,sqrt_nonneg (n:ℝ)]

lemma Z_bound (zc : znZ) (rh : RiemannHypothesis) (p : Band) (n : ℕ) (hx : 0 < |u p n|) :
    ‖Z p n‖ ≤ 30*log p.N*(1 + |u p n| * √p.N + 1/|u p n|) := by
  let x := u p n
  have ne : I*(x:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (abs_pos.mp hx))
  let v (y : ℝ) := sn13E (y*x)/(I*(x:ℂ))
  have hv (y : ℝ) : HasDerivAt v (sn13E (y*x)) y := by
    refine ((phase_der x y).div_const _).congr_deriv ?_
    exact mul_div_cancel_left₀ _ ne
  apply height zc rh p (phase_der x) _ hv zero_le_one hx.le (by positivity)
  · exact (sn13En _).le
  · intro t _
    rw [norm_mul,sn13En,mul_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  · intro t _
    simp [v,norm_div,norm_mul,sn13En,Real.norm_eq_abs,x]
  · unfold sn13E;fun_prop

lemma pointwise (zc : znZ) (rh : RiemannHypothesis) (hn : n ∈ p.I)
    (hu : dist p n ^ 2 ≤ √p.N) (hd : 0 < dist p n) :
    ‖φ p n‖ * dist p n ≤ 180 * log p.N := by
  have hn' := p.npos hn
  have hq := sqrt_pos.mpr p.pos
  have hx : 0 < |u p n| := pos_of_mul_pos_right hd hq.le
  have h1 : |u p n| ≤ 1 := by linarith [u_bd hn,p.he1]
  have h2 : |u p n| * √p.N* |u p n| ≤ 1 := by
    apply le_of_mul_le_mul_left _ hq
    unfold dist at hu
    linarith
  have hl := p.logs
  have hz : ‖Z p n‖* |u p n| ≤ 90*log p.N := by
    refine (mul_le_mul_of_nonneg_right (Z_bound zc rh p n hx) hx.le).trans ?_
    rw [mul_assoc,add_mul,add_mul,one_mul,div_mul_cancel₀ _ hx.ne']
    exact (mul_le_mul_of_nonneg_left (by linarith : |u p n| + |u p n| * √p.N* |u p n| + 1 ≤ 3)
      (by positivity : 0 ≤ 30*log p.N)).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right (phi_bound hn) hd.le).trans ?_
  rw [dist,div_mul_eq_mul_div,div_le_iff₀ (sqrt_pos.mpr hn')]
  exact (le_of_eq (by ring : ‖Z p n‖*(√p.N* |u p n|) = ‖Z p n‖* |u p n| * √p.N)).trans
    ((mul_le_mul hz (sqrt_lb hn) hq.le (by positivity)).trans_eq (by ring))

lemma displacement (hn : n ∈ p.I) : |(n:ℝ)-p.X| ≤ √p.N*dist p n := by
  have hx : 0 < p.X := by linarith [p.x]
  have hn' := p.npos hn
  have hN : (n:ℝ) ≤ p.N := by exact_mod_cast p.nhi hn
  rw [dist,← mul_assoc,mul_self_sqrt (by positivity)]
  have h (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : x-y ≤ x*log (x/y) := by
    have hl := log_le_sub_one_of_pos (div_pos hy hx)
    rw [← inv_div,log_inv] at hl
    field_simp at hl
    linarith
  apply abs_le.mpr
  constructor
  · have hh := h p.X n hx hn'
    rw [← inv_div,log_inv] at hh
    have h2 : p.X*(-u p n) ≤ p.N* |u p n| :=
      (mul_le_mul_of_nonneg_left (neg_le_abs _) hx.le).trans
        (mul_le_mul_of_nonneg_right (by linarith [p.hX]) (abs_nonneg _))
    unfold u at *
    linarith
  exact (h n p.X hn' hx).trans
    ((mul_le_mul_of_nonneg_left (le_abs_self _) hn'.le).trans (mul_le_mul_of_nonneg_right hN (abs_nonneg _)))
end
end ND5

namespace ND5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open TriangleLogSavingN04cV2

variable {p : Band} {K t : ℝ}

def ball (p : Band) (r : ℝ) := p.I.filter (fun n => dist p n < r)

lemma local_mass (hs : Sieve p.N K) {r : ℝ} (hr : 1 ≤ r) :
    ∑ n ∈ ball p r, ‖z n‖ ≤ K*(√p.N*r) := by
  refine hs _ _ (le_mul_of_one_le_right (sqrt_nonneg _) hr) ?_ ?_
  · intro n h
    have hn := (mem_filter.mp h).1
    exact ⟨Nat.one_le_iff_ne_zero.mpr (by have := p.npos hn; intro h0; simp [h0] at this), p.nhi hn⟩
  have h (n : ℕ) (hn : n ∈ ball p r) : |(n:ℝ)-p.X| ≤ √p.N*r := by
    obtain ⟨hi,hj⟩ := mem_filter.mp hn
    exact (displacement hi).trans (mul_le_mul_of_nonneg_left hj.le (sqrt_nonneg _))
  intro i hi j hj
  linarith [(abs_le.mp (h i hi)).1,(abs_le.mp (h j hj)).2]

lemma layer (zc : znZ) (rh : RiemannHypothesis) (hk : 0 < K) (hs : Sieve p.N K)
    (ht : 1 ≤ t) (k : ℕ) (hu : (t^k)^2 ≤ √p.N) :
    ∑ n ∈ ball p (t^k), ‖z n*φ p n‖ ≤
      ((k:ℝ)+1)*180*K*√p.N*log p.N*t := by
  have hn := p.pos
  have hl : 1 ≤ log p.N := by linarith [p.logs]
  induction k with
  | zero =>
    rw [pow_zero]
    refine (sum_le_sum ?_).trans ((local_mass hs le_rfl).trans ?_)
    · intro n hn
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (phi_one (mem_filter.mp hn).1)
    simp only [Nat.cast_zero,zero_add,one_mul,mul_one]
    calc
      _ ≤ 180*K*√p.N*1*1 := by nlinarith [show 0 ≤ K*√p.N by positivity]
      _ ≤ _ := by gcongr
  | succ k ih =>
    have hc := pow_le_pow_right₀ ht (Nat.le_succ k)
    have hu' : (t^k)^2 ≤ √p.N := (pow_le_pow_left₀ (by positivity) hc 2).trans hu
    have hsub : ball p (t^k) ⊆ ball p (t^(k+1)) := fun n hn =>
      mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.trans_le hc⟩
    let J := ball p (t^(k+1)) \ ball p (t^k)
    have h1 : (∑ n ∈ J, ‖z n*φ p n‖) ≤ 180*K*√p.N*log p.N*t := by
      have h2 : (∑ n ∈ J, ‖z n‖) ≤ K*(√p.N*t^(k+1)) :=
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => norm_nonneg _)).trans
          (local_mass hs (one_le_pow₀ ht))
      have hp : 0 < t^k := by positivity
      apply le_of_mul_le_mul_right _ hp
      rw [Finset.sum_mul]
      calc
        _ ≤ ∑ n ∈ J, ‖z n‖*(180*log p.N) := by
          refine sum_le_sum fun n hn => ?_
          obtain ⟨ha,hb⟩ := mem_sdiff.mp hn
          obtain ⟨hi,hj⟩ := mem_filter.mp ha
          have hg : t^k ≤ dist p n := le_of_not_gt fun h => hb (mem_filter.mpr ⟨hi,h⟩)
          have hq := pointwise zc rh hi
            ((pow_le_pow_left₀ (hp.le.trans hg) hj.le 2).trans hu) (hp.trans_le hg)
          rw [norm_mul,mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans hq) (norm_nonneg _)
        _ ≤ (K*(√p.N*t^(k+1)))*(180*log p.N) := by
          rw [← Finset.sum_mul];exact mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by rw [pow_succ];ring
    rw [← sum_sdiff hsub]
    refine (add_le_add h1 (ih hu')).trans_eq ?_
    push_cast;ring

def step (N : ℕ) := √(√(log N))

lemma step_ge (p : Band) : 1 ≤ step p.N := by
  have h : 1 ≤ log p.N := by linarith [p.logs]
  unfold step
  exact one_le_sqrt.mpr (one_le_sqrt.mpr h)

lemma main_mass (zc : znZ) (rh : RiemannHypothesis) (hk : 0 < K) (hs : Sieve p.N K)
    (hu : log p.N^24 ≤ √p.N) :
    ∑ n ∈ ball p (log p.N^12), ‖z n*φ p n‖ ≤
      8820*K*√p.N*log p.N*step p.N := by
  have he : step p.N ^ 48 = log p.N^12 := by
    have hl := p.logs
    unfold step
    rw [show 48 = 2*24 by decide,pow_mul,sq_sqrt (sqrt_nonneg _),show 24 = 2*12 by decide,
      pow_mul,sq_sqrt (by linarith)]
  rw [← he]
  refine (layer zc rh hk hs (step_ge p) 48 ?_).trans_eq (by norm_num)
  rw [he,← pow_mul]; exact hu
end
end ND5

namespace ND5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open TriangleLogSavingN04cV2

variable {p : Band} {C : ℝ}

def window (p : Band) := log p.N ^ 12 / √p.N
def both (p : Band) := wing p 1 (window p) + wing p (-1) (window p)
def middle (p : Band) := φ p - both p

lemma window_pos (p : Band) : 0 < window p := by
  have := p.logs
  have := p.pos
  unfold window
  positivity

lemma outer_le (h1 : log p.N^24 ≤ √p.N) (h2 : p.η*log p.N^12 ≤ 1) :
    outerCost p (window p) ≤ 1800*√p.N/log p.N^11 := by
  have hl : 1 ≤ log p.N := by linarith [p.logs]
  have hp := p.pos
  have hu := (pow_le_pow_right₀ hl (by decide : 12 ≤ 24)).trans h1
  have hq : 0 < √p.N := by positivity
  unfold outerCost window
  rw [one_div,inv_div,le_div_iff₀ (by positivity)]
  field_simp
  linarith [mul_le_mul_of_nonneg_right h2 hq.le]

lemma both_cost (zc : znZ) (rh : RiemannHypothesis)
    (h1 : log p.N^24 ≤ √p.N) (h2 : p.η*log p.N^12 ≤ 1) :
    Cost p (both p) (3600*√p.N/log p.N^11) := by
  intro c R hr ht
  have hh : test p c (both p) = test p c (wing p 1 (window p)) +
      test p c (wing p (-1) (window p)) := by
    simp only [both,test,Pi.add_apply,mul_add,sum_add_distrib]
  rw [hh]
  refine (norm_add_le _ _).trans ((add_le_add
    (wing_cost zc rh p (window_pos p) (s:=1) (.inl rfl) c R hr ht) (wing_cost zc rh p (window_pos p) (s:=-1) (.inr rfl) c R hr ht)).trans ?_)
  have ha := mul_le_mul_of_nonneg_right (outer_le h1 h2) hr
  exact (add_le_add ha ha).trans_eq (by ring)

lemma middle_cost (zc : znZ) (rh : RiemannHypothesis)
    (h1 : log p.N^24 ≤ √p.N) (h2 : p.η*log p.N^12 ≤ 1) :
    Cost p (middle p) (3602*√p.N) := by
  intro c R hr ht
  have hh : test p c (middle p) = test p c (φ p) - test p c (both p) := by
    simp only [middle,test,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [hh]
  refine (norm_sub_le _ _).trans ((add_le_add (phi_cost p c R hr ht)
    (both_cost zc rh h1 h2 c R hr ht)).trans ?_)
  have h0 : 1 ≤ log p.N^11 := one_le_pow₀ (by linarith [p.logs])
  linarith [mul_le_mul_of_nonneg_right (div_le_self (by positivity : 0 ≤ 3600*√p.N) h0) hr]

theorem tails (zc : znZ) (rh : RiemannHypothesis) (hc : 0 < C) (ht : sn13SN10Hyp C)
    (h1 : log p.N^24 ≤ √p.N) (h2 : p.η*log p.N^12 ≤ 1) :
    ‖T p (φ p) (φ p)‖ ≤ ‖T p (middle p) (middle p)‖ + 40000000*C*p.N := by
  have h := both_cost zc rh h1 h2
  have hl : 1 ≤ log p.N := by linarith [p.logs]
  have hn := p.pos
  have he : T p (φ p) (φ p) = T p (middle p) (middle p) +
      (T p (both p) (φ p) + T p (both p) (middle p)) := by
    rw [show T p (middle p) (middle p) = T p (φ p) (middle p)-T p (both p) (middle p)
      from T_sub p (φ p) (both p) (middle p),comm p (φ p) (middle p),
      show T p (middle p) (φ p) = T p (φ p) (φ p)-T p (both p) (φ p)
      from T_sub p (φ p) (both p) (φ p)]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    ((add_le_add (pairing hc ht (by positivity) (by positivity) h (phi_cost p))
      (pairing hc ht (by positivity) (by positivity) h (middle_cost zc rh h1 h2))).trans ?_)))
  unfold budget
  calc
    _ = 38923200*C*(√p.N)^2 / log p.N^2 := by field_simp;ring
    _ ≤ _ := by
      rw [sq_sqrt hn.le]
      exact (div_le_self (by positivity) (one_le_pow₀ hl)).trans (by gcongr;norm_num)
end
end ND5

namespace ND5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)

-- Growth estimates adapted from SN13.
lemma large :
    ∀ᶠ N : ℕ in atTop, 200 ≤ N ∧
      let A := (N : ℝ) ^ (1 / 4 : ℝ)
      let X := (N : ℝ) / 2
      let η := (N : ℝ) ^ (-1 / 10 : ℝ)
      12 ≤ A ∧ 12 ≤ Real.log A ∧ A + 10 ≤ Real.sqrt (N : ℝ) / 4 ∧
      4 ≤ X ∧ 4 ≤ Real.log X ∧ 1 ≤ Real.log (N : ℝ) ∧ η ≤ 1 / 4 ∧ 1 ≤ η * X ∧
      η * Real.log (N : ℝ)^12 ≤ 1 ∧ Real.log (N:ℝ)^24 ≤ √N := by
  
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hA : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hn
  have hx : Tendsto (fun N : ℕ => (N : ℝ) / 2) atTop atTop :=
    hn.atTop_div_const (by norm_num)
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp hn
  have hηX : Tendsto (fun N : ℕ => (N : ℝ) ^ (9 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop 12 (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_ge_atTop 200, hA.eventually_ge_atTop 12,
    hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12),
    hx.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 4),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hηX.eventually_ge_atTop 2,
    hn.eventually hs] with N hN ha hal hxl hnl het hxp h
  have h0 : (0 : ℝ) < N := by positivity
  have h1 : (200 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (N : ℝ) := by
    rw [← Real.rpow_mul_natCast h0.le, Real.sqrt_eq_rpow]
    norm_num
  refine ⟨hN, by linarith, hal, by nlinarith, by linarith, hxl, hnl, ?_, ?_, ?_⟩
  · rw [neg_div]
    exact le_of_lt het
  · have hmul : (N : ℝ) ^ (-1 / 10 : ℝ) * ((N : ℝ) / 2) = (N : ℝ) ^ (9 / 10 : ℝ) / 2 := by
      have hpow : (N : ℝ) ^ (-1 / 10 : ℝ) * (N : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add h0]
        norm_num
      linarith
    rw [hmul]
    linarith

  norm_num [Real.norm_eq_abs,abs_of_pos (show 0 < log N by linarith),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at h

  have hb : log N^12 ≤ (N:ℝ)^(1/10:ℝ) := h
  constructor
  · rw [neg_div, Real.rpow_neg h0.le,inv_mul_le_iff₀ (by positivity),mul_one]
    exact hb
  rw [show (24:ℕ) = 12*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) hb 2).trans ?_
  rw [← rpow_mul_natCast h0.le,Real.sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

lemma smaller (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, K ≤ ε*√(log N) := by
  have ht := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually_ge_atTop (K/ε)] with N h
  exact (div_le_iff₀' hε).mp h
-- The interval and growth lemmas are adapted from the community proof of SN13.
lemma span_eq {N : ℕ} {X η : ℝ} (hN : (N : ℝ) = 2 * X) (hx : 4 ≤ X)
    (he0 : 0 < η) (he : η ≤ 1 / 4) (hηX : 1 ≤ η * X) :
    let I := (Finset.Icc 1 N).filter (fun n : ℕ => X * (1 - η) ≤ (n : ℝ) ∧ (n : ℝ) ≤ X * (1 + η))
    let a₀ := ⌈X * (1 - η)⌉₊
    let b₀ := ⌊X * (1 + η)⌋₊
    1 ≤ a₀ ∧ a₀ ≤ b₀ ∧ b₀ ≤ N ∧ I = Finset.Icc a₀ b₀ ∧
    X * (1 - η) ≤ (a₀ : ℝ) ∧ (b₀ : ℝ) ≤ X * (1 + η) := by
  intro I a₀ b₀
  have hlo : 1 ≤ X * (1 - η) := by nlinarith
  have hhi : X * (1 + η) ≤ (N : ℝ) := by nlinarith
  have ha1 : 1 ≤ a₀ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hbN : b₀ ≤ N := Nat.floor_le_of_le hhi
  have hab_real : X * (1 - η) + 2 ≤ X * (1 + η) := by nlinarith
  have hab : a₀ ≤ b₀ := by
    have ha_lt : (a₀ : ℝ) < X * (1 - η) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hb_gt : X * (1 + η) - 1 < (b₀ : ℝ) := Nat.sub_one_lt_floor (X * (1 + η))
    have hlt : (a₀ : ℝ) < (b₀ : ℝ) := by linarith
    exact_mod_cast hlt.le
  have hIeq : I = Finset.Icc a₀ b₀ := by
    ext n
    simp only [I, mem_filter, mem_Icc, a₀, b₀]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨ha1.trans h1, h2.trans hbN⟩, Nat.ceil_le.mp h1, (Nat.le_floor_iff (by linarith)).mp h2⟩
  exact ⟨ha1, hab, hbN, hIeq, Nat.le_ceil _, Nat.floor_le (by linarith)⟩


end
end ND5

namespace ND5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open TriangleLogSavingN04cV2

variable {p : Band} {K C ε : ℝ}

lemma middle_eq (p : Band) (n : ℕ) :
    middle p n = if dist p n < log p.N^12 then φ p n else 0 := by
  have hq := sqrt_pos.mpr p.pos
  have hw := window_pos p
  have he : dist p n < log p.N ^ 12 ↔ |u p n| < window p :=
    (lt_div_iff₀' hq).symm
  simp only [he, abs_lt]
  rw [middle,Pi.sub_apply,both,Pi.add_apply,wing,wing,far,far,one_mul,neg_one_mul]
  rcases lt_or_ge (u p n) (window p) with h|h
  · rcases lt_or_ge (-u p n) (window p) with h'|h'
    · simp [not_le.mpr h,not_le.mpr h',h,show -window p < u p n by linarith]
    simp [not_le.mpr h,h',show ¬ -window p < u p n by linarith]
  simp [h,not_lt.mpr h,show ¬window p ≤ -u p n by linarith]

lemma mid_mass (zc : znZ) (rh : RiemannHypothesis) (hk : 0 < K) (hs : Sieve p.N K)
    (hu : log p.N^24 ≤ √p.N) :
    ∑ n ∈ p.I, ‖z n*middle p n‖ ≤ 8820*K*√p.N*log p.N*step p.N := by
  refine le_trans (le_of_eq ?_) (main_mass zc rh hk hs hu)
  rw [ball,sum_filter]
  exact sum_congr rfl fun n _ => by rw [middle_eq];split <;> simp

lemma T_bound (p : Band) (f : SeqC) :
    ‖T p f f‖ ≤ (∑ n ∈ p.I, ‖z n*f n‖)^2 := by
  rw [sq,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  split
  · exact (norm_mul _ _).le
  rw [norm_zero];positivity

def factor (K C : ℝ) := (8820*K)^2 + 40000000*C

theorem all_bound (zc : znZ) (rh : RiemannHypothesis) (hk : 0 < K) (hs : Sieve p.N K)
    (hc : 0 < C) (ht : sn13SN10Hyp C)
    (hu : log p.N^24 ≤ √p.N) (he : p.η*log p.N^12 ≤ 1) :
    ‖T p (φ p) (φ p)‖ ≤ factor K C * p.N * log p.N^2 * √(log p.N) := by
  have hl : 1 ≤ log p.N := by linarith [p.logs]
  refine (tails zc rh hc ht hu he).trans ?_
  have hm := (T_bound p (middle p)).trans (pow_le_pow_left₀ (by positivity) (mid_mass zc rh hk hs hu) 2)
  have hz : 1 ≤ log p.N^2 * √(log p.N) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hl) (one_le_sqrt.mpr hl)
  have h' := le_mul_of_one_le_right (by positivity : 0 ≤ 40000000*C*p.N) hz
  refine (add_le_add hm h').trans_eq ?_
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),step,sq_sqrt (sqrt_nonneg _)]
  unfold factor
  ring

lemma finish (zc : znZ) (rh : RiemannHypothesis) (hk : 0 < K) (hs : Sieve p.N K)
    (hc : 0 < C) (ht : sn13SN10Hyp C)
    (hu : log p.N^24 ≤ √p.N) (he : p.η*log p.N^12 ≤ 1)
    (heps : factor K C ≤ ε*√(log p.N)) :
    ‖T p (φ p) (φ p)‖ ≤ ε*p.N*log p.N^3 := by
  refine (all_bound zc rh hk hs hc ht hu he).trans ?_
  have hl : 0 ≤ log p.N := by linarith [p.logs]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right heps (Nat.cast_nonneg p.N))
    (sq_nonneg (log p.N))) (sqrt_nonneg _)).trans_eq ?_
  linear_combination ε*p.N*log p.N^2 * sq_sqrt hl

end
end ND5

namespace ND5
noncomputable section
open Real Finset MeasureTheory Filter
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)
open TriangleLogSavingN04cV2

def wide (p : Band) := (Icc 1 p.N).filter fun n : ℕ => p.X*(1-p.η) ≤ (n:ℝ)
def triangle (p : Band) (I : Finset ℕ) (h : ℕ → ℕ → ℂ) :=
  ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ p.N then h n m else 0
theorem narrow (p : Band) (h : ℕ → ℕ → ℂ) :
    triangle p (wide p) h = triangle p p.I h := by
  have hs : p.I ⊆ wide p := by
    rw [Band.I,p.hI]
    intro n hn
    obtain ⟨hi,hl,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hi,hl⟩
  have hi (n m : ℕ) (hn : n ∈ wide p) (hm : m ∈ wide p) (ht : n+m ≤ p.N) : n ∈ p.I := by
    obtain ⟨hj,hl⟩ := mem_filter.mp hn
    have hu := (mem_filter.mp hm).2
    have hadd : (n:ℝ)+m ≤ p.N := by exact_mod_cast ht
    rw [Band.I,p.hI]
    exact mem_filter.mpr ⟨hj,hl,by linarith [p.hX]⟩
  unfold triangle
  symm
  trans ∑ n ∈ p.I, ∑ m ∈ wide p, if n+m ≤ p.N then h n m else 0
  · refine sum_congr rfl fun n hn => sum_subset hs fun m hm hno => ite_eq_right ?_
    exact fun ht => hno (hi m n hm (hs hn) (by omega))
  refine sum_subset hs fun n hn hno => sum_eq_zero fun m hm => ite_eq_right ?_
  exact fun ht => hno (hi n m hn hm ht)


lemma target (p : Band) :
    triangle p (wide p) (fun n m => z n*z m*φ p n*φ p m) = T p (φ p) (φ p) := by
  rw [narrow]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  split <;> ring
end
end ND5

open Filter Real Finset MeasureTheory ND5
set_option maxHeartbeats 1200000 in
theorem Conjectures.TriangleLogSaving.N05dV2 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let takeBlock : ℝ → ℕ → ℝ → Finset ℝ → Prop := fun A cap B Γ =>
  full (Set.Ioc A B) Γ ∧ B ∈ Γ ∧ (∑ y ∈ Γ, mult y) ≤ cap ∧
  ∃ d : ℝ, B < d ∧ 0 < mult d ∧ (∀ y : ℝ, B < y → y < d → mult y = 0) ∧
    cap < (∑ y ∈ Γ, mult y) + mult d
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let X := (N:ℝ)/2
let L := Real.log X
let A := (N:ℝ)^(1/4:ℝ)
let x₀ := X*(1-(N:ℝ)^(-1/10:ℝ))
let cap := ⌊Real.sqrt x₀/4⌋₊
∃ (B : ℝ) (Γ : Finset ℝ), takeBlock A cap B Γ ∧
let Z : ℝ → ℂ := fun u => ∑ y ∈ Γ, (mult y:ℂ)*e (y*Real.log u)
let f : ℕ → ℂ := fun a => -Z ((a:ℝ)/X)/(Real.sqrt a:ℂ)
let sinc : ℝ → ℝ := fun u => if u = 0 then 1 else Real.sin u/u
let φ : ℕ → ℂ := fun a => (sinc (Real.pi*Real.log ((a:ℝ)/X)/L):ℂ)*f a
let I := (Finset.Icc 1 N).filter (fun a : ℕ => x₀ ≤ (a:ℝ))
let T : (ℕ → ℕ → ℂ) → ℂ := fun h =>
  ∑ a ∈ I, ∑ b ∈ I, if a+b ≤ N then h a b else 0
let z : ℕ → ℂ := fun a => ((ArithmeticFunction.vonMangoldt a - 1:ℝ):ℂ)
‖T (fun a b => z a*z b*φ a*φ b)‖ ≤ ε*(N:ℝ)*(Real.log N)^3) := by
  intro rh ρ mult full takeBlock e ε hε
  have zc : sn13ZnZ := Conjectures.Goldbach.ZetaZeroCountExplicit
  obtain ⟨C9,hC9,t9⟩ := Conjectures.TriangleLogSaving.SN9 rh
  obtain ⟨C,hC,t10⟩ := Conjectures.TriangleLogSaving.SN10 ⟨C9,hC9,t9⟩
  have ht : sn13SN10Hyp C := by
    intro X t a b hX ha hab hb ht
    exact (t10 X t t a b hX ⟨ha,hab,hb,ht⟩ ⟨ha,hab,hb,ht⟩).1
  obtain ⟨K,hK,hs⟩ := sieve_exists
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp ((large.and hs).and (smaller (factor K C) ε hε))
  obtain ⟨N₁,h100,hh⟩ := Conjectures.TriangleLogSaving.SN1V2 rh
  refine ⟨max N₀ N₁, le_trans h100 (le_max_right _ _), ?_⟩
  intro N hN X L A x₀ cap
  obtain ⟨⟨⟨h200,ha12,hla,hc,hx,hl4,hlog,he1,hex,he12,h24⟩,hsN⟩,heps⟩ := hN₀ N ((le_max_left _ _).trans hN)
  obtain ⟨B,⟨Γ,hg,hB,hm,hnext⟩,_⟩ := (hh N ((le_max_right _ _).trans hN)).1
  refine ⟨B,Γ,⟨hg,hB,hm,hnext⟩,?_⟩
  intro Z f sinc φ I T z
  have ha : 10 ≤ A := by change 12 ≤ A at ha12; linarith
  let η := (N:ℝ)^(-1/10:ℝ)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/4 := he1
  have hX : X = (N:ℝ)/2 := rfl
  have hx' : 4 ≤ X := hx
  have hx0 : x₀ = X*(1-η) := rfl
  have hAB : A ≤ B := ((hg B).mp hB).1.1.le
  have hg' : ∀ y, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y := by
    intro y
    rw [hg y]
    exact and_assoc
  have hcap : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ √N/4 := by
    have h1 : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ cap := Nat.cast_le.mpr hm
    have h2 : (cap:ℝ) ≤ √x₀/4 := Nat.floor_le (by positivity)
    have h3 : √x₀ ≤ √N := sqrt_le_sqrt (by nlinarith)
    linarith
  have hb := sn13YnCap zc rh Γ ha hla hAB hg' hcap hc
  obtain ⟨_,hab,_,hi,ha₀,hb₀⟩ :=
    span_eq (show (N:ℝ) = 2*X by rw [hX]; ring) hx' he he' hex
  let p : Band := ⟨N,X,L,η,A,B,Γ,⌈X*(1-η)⌉₊,⌊X*(1+η)⌋₊,h200,hX,rfl,hl4,he,he',hex,
    ha,hla,hAB,hb,hg',hcap,hab,ha₀,hb₀,hi.symm⟩
  have eq : T (fun n m => z n*z m*φ n*φ m) = ND5.T p (ND5.φ p) (ND5.φ p) := target p
  rw [eq]
  exact ND5.finish zc rh hK hsN hC ht h24 he12 heps
