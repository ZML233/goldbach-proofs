import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests

noncomputable section

-- ===== OAI.NumberTheory.RankCircuits.Window.Integral




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

lemma int_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : α → β} (h : MeasurePreserving φ μ ν)
    (g : β → E) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_eq] at *
  exact (integral_map h.measurable.aemeasurable hg).symm

variable {f g : α → ℝ} {c : ℝ}

lemma intable_of_bound (g : α → ℝ) (hg : Integrable g μ)
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x| ≤ g x) : Integrable f μ := by
  exact hg.mono' hf (Eventually.of_forall h)

lemma intable_c [IsFiniteMeasure μ]
    (hf : AEStronglyMeasurable f μ) (c : ℝ) (h : ∀ x, |f x| ≤ c) : Integrable f μ :=
  intable_of_bound _ (integrable_const c) hf h

lemma abs_int_bound (g : α → ℝ) (hg : Integrable g μ)
    (h : ∀ x, |f x| ≤ g x) (h' : ∫ x, g x ∂μ ≤ c) :
    |∫ x, f x ∂μ| ≤ c := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hg (Eventually.of_forall h)).trans h'

variable [IsProbabilityMeasure μ]

lemma abs_int_le (h : ∀ x, |f x| ≤ c) :
    |∫ x, f x ∂μ| ≤ c :=
  abs_int_bound (fun _ => c) (integrable_const c) h (by simp)

lemma abs_int_sub_le (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ x, |f x - g x| ≤ c) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ c := by
  rw [← integral_sub hf hg]
  exact abs_int_le h

lemma abs_int_sub_const_bound {a : ℝ} (g : α → ℝ) (hg : Integrable g μ)
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x - a| ≤ g x)
    (h' : ∫ x, g x ∂μ ≤ c) : |(∫ x, f x ∂μ) - a| ≤ c := by
  have hi := intable_of_bound g hg (hf.sub (aestronglyMeasurable_const (b := a))) h
  have hi' : Integrable f μ := by simpa using hi.add (integrable_const a)
  have hb := abs_int_bound (f := fun x => f x - a) g hg h h'
  simpa only [integral_sub hi' (integrable_const a), integral_const,
    probReal_univ, one_smul] using hb

lemma abs_int_sub_const {a : ℝ}
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, |f x - a| ≤ c) :
    |(∫ x, f x ∂μ) - a| ≤ c :=
  abs_int_sub_const_bound (fun _ => c) (integrable_const c) hf h (by simp)

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Kernel




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology

variable (S : Set Nat.Primes)

lemma mem_patch {d : ℝ} {q : PPIdx} : q ∈ patch S d ↔ q.1 ∈ S ∧ |d - shift q| ≤ 1 :=
  Set.Finite.mem_toFinset _

lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_right _ _

lemma tent_le (x : ℝ) : tent x ≤ width :=
  max_le (by linarith [abs_nonneg x]) width_pos.le

lemma tent_eq_zero {x : ℝ} (h : width ≤ |x|) : tent x = 0 :=
  max_eq_right (by linarith)

lemma patch_mem_of_small {d : ℝ} {q : PPIdx} (hp : q.1 ∈ S)
    (h : |d - shift q| < width) : q ∈ patch S d :=
  (mem_patch S).mpr ⟨hp, by linarith [width_lt_half]⟩

/-- Sum the kernel over any finite range containing its support. -/
lemma kernel_eq_sum (f : PPIdx → ℝ) (d : ℝ) (s : Finset PPIdx)
    (hs : ∀ q ∈ s, q.1 ∈ S)
    (hs' : ∀ q : PPIdx, q.1 ∈ S → |d - shift q| < width → q ∈ s) :
    kernel S f d = ∑ q ∈ s, weight q * tent (d - shift q) * f q := by
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro q hm hn
    rw [tent_eq_zero (not_lt.mp (mt (hs' q ((mem_patch S).mp hm).1) hn))]
    simp
  · intro q hm hn
    rw [tent_eq_zero (not_lt.mp (mt (patch_mem_of_small S (hs q hm)) hn))]
    simp

lemma kernel_eq_near (f : PPIdx → ℝ) {d d' : ℝ} (hd : |d - d'| ≤ 1 / 2) :
    kernel S f d = ∑ q ∈ patch S d', weight q * tent (d - shift q) * f q := by
  apply kernel_eq_sum _ _ _ _ (fun q h => ((mem_patch S).mp h).1)
  intro q hp h
  refine (mem_patch S).mpr ⟨hp, ?_⟩
  rw [abs_lt] at h
  rw [abs_le] at hd ⊢
  constructor <;> linarith [width_lt_half]

lemma continuous_kernel (f : PPIdx → ℝ) : Continuous (kernel S f) := by
  refine continuous_iff_continuousAt.mpr fun d => ?_
  refine ContinuousAt.congr (f := fun x =>
    ∑ q ∈ patch S d, weight q * tent (x - shift q) * f q) ?_ ?_
  · unfold tent
    fun_prop
  · filter_upwards [Metric.ball_mem_nhds d (show (0:ℝ) < 1/2 by norm_num)] with x h
    rw [Metric.mem_ball, Real.dist_eq] at h
    exact (kernel_eq_near S f h.le).symm

lemma continuous_Z : Continuous (Z S) :=
  (continuous_kernel _ _).sub (by fun_prop)

lemma continuous_K (θ : Nat.Primes → ℝ) : Continuous (K S θ) :=
  continuous_kernel _ _

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Cell.Palette




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


lemma Palette.meas_fp (P : Palette) : Measurable P.c := P.meas
instance Palette.prob_inst (P : Palette) : MeasureTheory.IsProbabilityMeasure P.base := P.prob

namespace Palette

open Set
variable (P : Palette)

lemma cap_pos : 0 < P.cap := (P.mem 0).1.trans_le (P.mem 0).2

lemma n_real : 1 ≤ (P.n : ℝ) := by exact_mod_cast P.np

lemma period_le : P.period ≤ width := div_le_self width_pos.le P.n_real

lemma wrap_mem (x : ℝ) : P.wrap x ∈ Ioc 0 P.period := by
  simpa [wrap] using toIocMod_mem_Ioc P.period_pos 0 x

lemma wrap_self {x : ℝ} (h : x ∈ Ioc 0 P.period) : P.wrap x = x :=
  (toIocMod_eq_self _).mpr (by simpa)

lemma wrap_wrap (x : ℝ) : P.wrap (P.wrap x) = P.wrap x := P.wrap_self (P.wrap_mem x)

lemma measurable_wrap : Measurable P.wrap := by
  unfold wrap
  simp_rw [show toIocMod P.period_pos 0 = (fun x => _) from
    funext (toIocMod_eq_sub_fract_mul P.period_pos 0)]
  (have := @Palette.meas_fp; fun_prop)

instance : IsProbabilityMeasure P.unif := by
  constructor
  simp [unif]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr P.period_pos).ne'
    ENNReal.ofReal_ne_top

lemma int_unif (f : ℝ → ℝ) :
    ∫ x, f x ∂P.unif = P.period⁻¹ * ∫ x in (0:ℝ)..P.period, f x := by
  rw [unif, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal P.period_pos.le, smul_eq_mul,
    intervalIntegral.integral_of_le P.period_pos.le]

lemma int_rotate (t : ℝ) (f : ℝ → ℝ) :
    ∫ x, f (P.wrap (t+x)) ∂P.unif = ∫ x, f x ∂P.unif := by
  have hp : Function.Periodic (fun x => f (P.wrap x)) P.period :=
    fun x => congrArg f (toIocMod_periodic P.period_pos 0 x)
  rw [int_unif, int_unif, intervalIntegral.integral_comp_add_left (fun x => f (P.wrap x)), add_zero, hp.intervalIntegral_add_eq _ 0, zero_add,
    intervalIntegral.integral_of_le P.period_pos.le,
    intervalIntegral.integral_of_le P.period_pos.le]
  exact congrArg (_ * ·) (setIntegral_congr_fun measurableSet_Ioc
    (fun _ hx => congrArg f (P.wrap_self hx)))

def law : Measure Style := P.unif.prod P.base

instance : IsProbabilityMeasure P.law := by unfold law; infer_instance

lemma meas_atStyle : Measurable (Function.uncurry P.atStyle) := by
  unfold Function.uncurry atStyle; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; fun_prop)

lemma at_mp (t : ℝ) : MeasurePreserving (P.atStyle t) P.law P.law := by
  suffices h : MeasurePreserving (fun x => P.wrap (t+x)) P.unif P.unif from
    h.prod (MeasurePreserving.id _)
  have hm : Measurable (fun x => P.wrap (t+x)) := by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; fun_prop)
  refine ⟨hm, ?_⟩
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one hs,
    ← integral_indicator_one hs, integral_map hm.aemeasurable, int_rotate]
  exact aestronglyMeasurable_const.indicator hs

lemma meas_z : Measurable P.z := by unfold z; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; fun_prop)
lemma meas_C : Measurable P.C := by unfold C; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; fun_prop)
lemma meas_f : Measurable P.f := by unfold f; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; fun_prop)

lemma z_lower (x : ℝ) : 1 ≤ P.z x := one_le_exp (half_pos (P.wrap_mem x).1).le

lemma z_upper (x : ℝ) : P.z x ≤ 1 + P.period := by
  unfold z
  apply le_trans (b := exp (P.period / 2))
  · gcongr; exact (P.wrap_mem x).2
  have hp := P.period_pos
  have hu := P.period_le.trans_lt width_lt_half
  apply (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma z_le (x : ℝ) : P.z x ≤ 2 :=
  (P.z_upper _).trans (by linarith [P.period_le, width_lt_half])

lemma C_pos (a : Style) : 0 < P.C a :=
  mul_pos (zero_lt_one.trans_le (P.z_lower _)) (P.mem _).1

lemma C_le (a : Style) : P.C a ≤ 2*P.cap :=
  mul_le_mul (P.z_le _) (P.mem _).2 (P.mem _).1.le (by norm_num)

lemma C_sub (a : Style) : |P.C a - P.c a.2| ≤ P.period * P.cap := by
  rw [C, ← sub_one_mul, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (P.z_lower _)), abs_of_pos (P.mem _).1]
  exact mul_le_mul (by linarith [P.z_upper a.1]) (P.mem _).2 (P.mem _).1.le P.period_pos.le

lemma expWrap_le (x : ℝ) : exp (-P.wrap x) ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (P.wrap_mem _).1.le)

lemma norm_ge : 1/2 ≤ P.norm := calc
  _ = ∫ _x, (1/2:ℝ) ∂P.unif := by simp
  _ ≤ _ := by
    unfold norm
    refine integral_mono (integrable_const _) (intable_c (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; fun_prop)) 1
      (fun x => by rw [abs_of_pos (exp_pos _)]; exact P.expWrap_le x)) ?_
    intro x
    linarith [add_one_le_exp (-P.wrap x), (P.wrap_mem x).2, P.period_le, width_lt_half]

lemma norm_pos : 0 < P.norm := (by norm_num : (0:ℝ) < 1/2).trans_le P.norm_ge

lemma f_pos (x : ℝ) : 0 < P.f x := div_pos (exp_pos _) P.norm_pos

lemma f_le (x : ℝ) : P.f x ≤ 2 :=
  (div_le_iff₀ P.norm_pos).mpr (by linarith [P.expWrap_le x, P.norm_ge])

lemma int_f : ∫ x, P.f x ∂P.unif = 1 := by
  unfold f
  rw [integral_div]
  exact div_self P.norm_pos.ne'

lemma intable_f : Integrable P.f P.unif :=
  intable_c (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; fun_prop)) 2 (fun x => by rw [abs_of_pos (P.f_pos _)]; exact P.f_le x)

lemma law_f : ∫ a, P.f a.1 ∂P.law = 1 :=
  (int_map measurePreserving_fst P.f (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; fun_prop))).trans P.int_f

end Palette

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Thin.Spacing




namespace Conjectures.Bsd.SeedTests.Window


variable {ι : Type*}

lemma Spaced.subset {s t : Finset ι} {x : ι → ℝ}
    (hs : Spaced s x) (ht : t ⊆ s) : Spaced t x :=
  fun i hi j hj => hs i (ht hi) j (ht hj)

lemma Separated.subset {s t : Finset ι} {x : ι → ℝ}
    (hs : Separated s x) (ht : t ⊆ s) : Separated t x :=
  ⟨hs.spaced.subset ht, fun i hi j hj k hk => hs.avoid i (ht hi) j (ht hj) k (ht hk)⟩

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Thin.Collapse




namespace Conjectures.Bsd.SeedTests.Window

open Finset


variable {ι : Type*}

lemma off_add_diag (s : Finset ι) (m : ι → ℝ) (F : ι → ι → ℝ) :
    off s m F + ∑ i ∈ s, m i ^ 2 * F i i =
      ∑ i ∈ s, ∑ j ∈ s, m i * m j * F i j := by
  classical
  rw [← sum_product', ← diag_union_offDiag, sum_union (disjoint_diag_offDiag _),
    sum_diag, add_comm]
  simp only [off, sq]

lemma off_congr {s : Finset ι} {m : ι → ℝ} {F G : ι → ι → ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → F i j = G i j) : off s m F = off s m G := by
  apply sum_congr rfl
  intro p hp
  obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp hp
  rw [h _ hi _ hj hne]

namespace Thin

variable (F : ι → ι → ℝ)

private def energy (s : Finset ι) (m : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, m i * m j * F i j

private def row (s : Finset ι) (m : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ s, m j * (F i j + F j i)

private lemma energy_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    {m n : ι → ℝ} (hm : ∀ j ∈ s, n j = m j) :
    energy F (insert i s) n =
      energy F s m + n i * row F s m i + n i ^ 2 * F i i := by
  unfold energy row
  simp_rw [sum_insert hi]
  rw [sum_add_distrib, mul_sum]
  have h₁ :
      (∑ j ∈ s, n i * n j * F i j) + (∑ j ∈ s, n j * n i * F j i) =
      ∑ j ∈ s, n i * (m j * (F i j + F j i)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [hm j hj]; ring
  have h₂ : (∑ j ∈ s, ∑ k ∈ s, n j * n k * F j k) =
      ∑ j ∈ s, ∑ k ∈ s, m j * m k * F j k :=
    sum_congr rfl fun j hj => sum_congr rfl fun k hk => by rw [hm j hj, hm k hk]
  rw [h₂, ← h₁]
  ring

private lemma energy_nonpos_iff (D : ℝ) (hd : ∀ i, F i i = -D) (s : Finset ι) (m : ι → ℝ) :
    energy F s m ≤ 0 ↔ off s m F ≤ D * ∑ i ∈ s, m i ^ 2 := by
  rw [energy, ← off_add_diag]
  simp_rw [hd]
  rw [← sum_mul, mul_neg, ← sub_eq_add_neg, sub_nonpos, mul_comm]

/-- It is enough to bound off-diagonal energy on cliques, if all
incompatible pairs and diagonals pay the same penalty. -/
lemma collapse (R : ι → ι → Prop) (D : ℝ)
    (hd : ∀ i, F i i = -D)
    (hedge : ∀ i j, ¬ R i j → F i j = -D ∧ F j i = -D)
    (h : ∀ (s : Finset ι), (∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j) →
      ∀ m : ι → ℝ, (∀ i, 0 < m i) → off s m F ≤ D * ∑ i ∈ s, m i ^ 2)
    (s : Finset ι) (m : ι → ℝ) (hm : ∀ i, 0 < m i) :
    off s m F ≤ D * ∑ i ∈ s, m i ^ 2 := by
  classical
  rw [← energy_nonpos_iff F D hd]
  induction s using Finset.strongInductionOn generalizing m with
  | _ s ih =>
    by_cases hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j
    · exact (energy_nonpos_iff F D hd ..).mpr (h s hc m hm)
    push Not at hc
    obtain ⟨i,hi,j,hj,hne,hbad⟩ := hc
    obtain ⟨h₁,h₂⟩ := hedge i j hbad
    let t := s \ {i,j}
    have ht₁ : i ∉ t := by simp [t]
    have ht₂ : j ∉ t := by simp [t]
    have hs : s = insert i (insert j t) := by
      ext; simp [t]; grind
    have hni : i ∉ insert j t := by simp [hne, ht₁]
    have hnj : j ∉ insert i t := by simp [hne.symm, ht₂]
    have key (k : ι) (hk : k ∉ t) (hks : insert k t ⊂ s) :
        energy F t m + (m i + m j) * row F t m k + (m i + m j)^2 * (-D) ≤ 0 := by
      let n (l : ι) := if k = l then m i + m j else m l
      have hmn (l) (hl : l ∈ t) : n l = m l := ite_eq_right (by rintro rfl; contradiction)
      have hn (l) : 0 < n l := by
        unfold n; split
        · exact add_pos (hm _) (hm _)
        · exact hm _
      have := ih _ hks n hn
      rw [energy_insert F hk hmn, show n k = _ by exact ite_eq_left rfl, hd] at this
      exact this
    have hj' := key j ht₂ (by rw [hs]; exact ssubset_insert hni)
    have hi' := key i ht₁ (by rw [hs, insert_comm i j]; exact ssubset_insert hnj)
    have he : row F (insert j t) m i = m j * (-D + -D) + row F t m i := by
      rw [row, sum_insert ht₂, h₁, h₂]; rfl
    rw [hs, energy_insert F hni (m := m) (fun _ _ => rfl),
      energy_insert F ht₂ (m := m) (fun _ _ => rfl), he, hd, hd]
    rcases le_total (row F t m i) (row F t m j) with hle|hle
    · linarith only [hj', mul_le_mul_of_nonneg_left hle (hm i).le]
    · linarith only [hi', mul_le_mul_of_nonneg_left hle (hm j).le]

end Thin

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Heat.Gauss




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology
open ProbabilityTheory


lemma gauss_neg : MeasurePreserving (fun x => -x) gauss gauss :=
  ⟨by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; fun_prop), by rw [gauss, gaussianReal_map_neg, neg_zero]⟩

lemma gauss_mean : ∫ x, x ∂gauss = 0 :=
  integral_id_gaussianReal

lemma gauss_sq : ∫ x, x^2 ∂gauss = 2 := by
  rw [← variance_of_integral_eq_zero (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; fun_prop)) gauss_mean,
    gauss, variance_fun_id_gaussianReal]
  norm_num

lemma gauss_intable_sq : Integrable (fun x => x^2) gauss := by
  by_contra h
  have := gauss_sq
  rw [integral_undef h] at this
  norm_num at this

lemma gauss_intable : Integrable (fun x => x) gauss :=
  (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl

lemma gauss_abs : ∫ x, |x| ∂gauss ≤ 2 := calc
  _ ≤ ∫ x, 1 + x^2/2 ∂gauss :=
    integral_mono gauss_intable.abs ((integrable_const _).add (gauss_intable_sq.div_const _))
      (fun x => abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)], by nlinarith [sq_nonneg (x-1)]⟩)
  _ ≤ 2 := by
    rw [integral_add (integrable_const _) (gauss_intable_sq.div_const _),
      integral_div, gauss_sq]
    norm_num

lemma gauss_exp : ∫ x, exp (x^2/8) ∂gauss = √2 := by
  rw [gauss, integral_gaussianReal_eq_integral_smul (by norm_num)]
  have heq (x : ℝ) : gaussianPDFReal 0 2 x • exp (x^2/8) =
      (√(2 * π * 2))⁻¹ * exp (-(1/8) * x^2) := by
    rw [gaussianPDFReal_def, smul_eq_mul, mul_assoc, ← exp_add]
    push_cast
    ring_nf
  simp_rw [heq]
  rw [integral_const_mul, integral_gaussian, ← sqrt_inv, ← sqrt_mul (by positivity)]
  congr 1
  field_simp; ring

lemma gauss_intable_exp : Integrable (fun x => exp (x^2/8)) gauss := by
  by_contra h
  have := gauss_exp.symm.trans (integral_undef h)
  exact (by positivity : √(2:ℝ) ≠ 0) this

lemma sqrt_two_le : √(2:ℝ) ≤ 2 := by
  rw [sqrt_le_iff]
  norm_num

/-- Estimate an integral by splitting Gaussian bulk and tail. -/
lemma gauss_split {f : ℝ → ℝ} {s M ε : ℝ}
    (hs : 0 ≤ s) (he : 0 ≤ ε)
    (h : ∀ x, |f x| ≤ M) (h' : ∀ x, |x| ≤ s → |f x| ≤ ε) :
    |∫ x, f x ∂gauss| ≤ ε + M * exp (-(s^2/8)) * 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0)
  apply abs_int_bound (fun x => ε + M * exp (-(s^2/8)) * exp (x^2/8))
    ((integrable_const _).add (gauss_intable_exp.const_mul _))
  · intro x
    by_cases hx : |x| ≤ s
    · exact (h' x hx).trans (le_add_of_nonneg_right (by positivity))
    · rw [mul_assoc, ← exp_add]
      exact (h x).trans (le_add_of_nonneg_of_le he (le_mul_of_one_le_right hM
        (one_le_exp_iff.mpr (by nlinarith [not_le.mp hx, sq_abs x]))))
  · rw [integral_add (integrable_const _) (gauss_intable_exp.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, gauss_exp]
    gcongr
    exact sqrt_two_le

section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {X Y : α → ℝ}

lemma gauss_product_tail
    (hx : MeasurePreserving X μ gauss) (hy : MeasurePreserving Y μ gauss)
    {a : ℝ} (ha : 0 ≤ a) {f : α → ℝ}
    (h : ∀ w, |f w| ≤ 2 * (|X w| * |Y w|))
    (h' : ∀ w, |X w| ≤ a → f w = 0) :
    |∫ w, f w ∂μ| ≤ 128 * exp (-(a^2/16)) := by
  have ix : Integrable (fun w => exp (X w ^ 2 / 8)) μ :=
    hx.integrable_comp_of_integrable gauss_intable_exp
  have iy : Integrable (fun w => exp (Y w ^ 2 / 8)) μ :=
    hy.integrable_comp_of_integrable gauss_intable_exp
  apply abs_int_bound
    (fun w => 32 * exp (-(a^2/16)) * (exp (X w ^ 2 / 8) + exp (Y w ^ 2 / 8)))
    ((ix.add iy).const_mul _)
  · intro w
    by_cases hw : |X w| ≤ a
    · rw [h' w hw, abs_zero]; positivity
    let z := max (X w ^ 2) (Y w ^ 2)
    have ha' : a^2 ≤ z :=
      le_max_of_le_left (by nlinarith [not_le.mp hw, sq_abs (X w)])
    calc
      _ ≤ 2 * z := by
        apply (h w).trans
        have hx' : X w ^ 2 ≤ z := le_max_left ..
        have hy' : Y w ^ 2 ≤ z := le_max_right ..
        linarith only [sq_nonneg (|X w| - |Y w|), sq_abs (X w), sq_abs (Y w), hx', hy']
      _ ≤ 32 * exp (-(a^2/16)) * exp (z/8) := by
        rw [mul_assoc, ← exp_add]
        linarith only [ha', add_one_le_exp (-(a^2/16)+z/8)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold z
        rcases max_choice (X w ^ 2) (Y w ^ 2) with h|h
        · rw [h]; exact le_add_of_nonneg_right (by positivity)
        · rw [h]; exact le_add_of_nonneg_left (by positivity)
  · rw [integral_const_mul, integral_add ix iy,
      int_map hx (fun x => exp (x^2/8)) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; fun_prop)),
      int_map hy (fun x => exp (x^2/8)) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; fun_prop)), gauss_exp]
    calc
      _ ≤ 32 * exp (-(a^2/16)) * (2+2) := by gcongr <;> exact sqrt_two_le
      _ = _ := by ring

end

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Rail.Basic




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


lemma continuous_rot : Continuous (Function.uncurry rot) := by
  unfold Function.uncurry rot; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; fun_prop)

lemma measurable_rot : Measurable (Function.uncurry rot) :=
  continuous_rot.measurable

lemma rot_rot (θ φ : ℝ) (v : ℝ × ℝ) : rot θ (rot φ v) = rot (θ + φ) v := by
  simp only [rot, cos_add, sin_add]
  congr 1 <;> ring

lemma rot_zero (v : ℝ × ℝ) : rot 0 v = v := by simp [rot]

lemma continuous_railShift (d θ : ℝ) : Continuous (railShift d θ) := by
  unfold railShift; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; fun_prop)

lemma measurable_railShift (d θ : ℝ) : Measurable (railShift d θ) :=
  (continuous_railShift _ _).measurable

namespace Rail

variable {d θ : ℝ} (R : Rail d θ)

lemma fst : MeasurePreserving Prod.fst R.μ volume := by
  have h := measurePreserving_fst.comp R.marginal
  exact h

instance : SigmaFinite R.μ := R.fst.sigmaFinite

lemma step (n : ℕ) : MeasurePreserving (railShift (n*d) (n*θ)) R.μ R.μ := by
  induction n with
  | zero =>
    have : railShift ((0:ℕ)*d) ((0:ℕ)*θ) = id := by
      funext z; simp [railShift, rot_zero]
    rw [this]
    exact MeasurePreserving.id _
  | succ n ih =>
    have : railShift (n.succ*d) (n.succ*θ) = railShift (n*d) (n*θ) ∘ railShift d θ := by
      funext z
      simp [railShift, add_mul, rot_rot]
      ring
    rw [this]
    exact ih.comp R.invariant

lemma rot_marginal (n : ℕ) :
    MeasurePreserving (fun z => (z.1,(rot (n*θ) z.2).1)) R.μ (volume.prod gauss) := by
  have h := ((measurePreserving_add_right volume (-(n*d))).prod
    (MeasurePreserving.id gauss)).comp (R.marginal.comp (R.step n))
  simpa only [Function.comp_def, Prod.map_apply, railShift, id_eq, add_neg_cancel_right] using h

lemma strip_fst {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurePreserving Prod.fst (R.strip s) (volume.restrict s) :=
  R.fst.restrict_preimage hs

lemma strip_univ {s : Set ℝ} (hs : MeasurableSet s) :
    R.strip s Set.univ = volume s := by
  rw [strip, Measure.restrict_apply_univ]
  exact R.fst.measure_preimage hs.nullMeasurableSet

lemma strip_finite {s : Set ℝ} (hs : MeasurableSet s) (hf : volume s ≠ ⊤) :
    IsFiniteMeasure (R.strip s) :=
  ⟨by rw [R.strip_univ hs]; exact hf.lt_top⟩

instance (a b : ℝ) : IsFiniteMeasure (R.strip (Set.Ioc a b)) :=
  R.strip_finite measurableSet_Ioc measure_Ioc_lt_top.ne

lemma strip_rot {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    MeasurePreserving (fun z => (z.1,(rot (n*θ) z.2).1))
      (R.strip s) ((volume.restrict s).prod gauss) := by
  have h := (R.rot_marginal n).restrict_preimage (hs.preimage measurable_fst)
  rw [show (volume.prod gauss).restrict (Prod.fst ⁻¹' s)
    = (volume.restrict s).prod gauss by
    rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) by ext; simp,
      ← Measure.prod_restrict, Measure.restrict_univ]] at h
  exact h

lemma strip_marginal {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurePreserving (fun z => (z.1,z.2.1))
      (R.strip s) ((volume.restrict s).prod gauss) := by
  simpa [rot_zero] using R.strip_rot hs 0

lemma strip_step (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurePreserving (railShift (n*d) (n*θ))
      (R.strip ((fun x => x+n*d) ⁻¹' s)) (R.strip s) :=
  (R.step n).restrict_preimage (hs.preimage measurable_fst)

lemma strip_step_Ioc (n : ℕ) (a b : ℝ) :
    MeasurePreserving (railShift (n*d) (n*θ))
      (R.strip (Set.Ioc a b)) (R.strip (Set.Ioc (a+n*d) (b+n*d))) := by
  rw [show Set.Ioc a b = (fun x => x+n*d) ⁻¹' Set.Ioc (a+n*d) (b+n*d) by ext; simp]
  exact R.strip_step n measurableSet_Ioc

end Rail

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Heat.Clip




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


lemma clip_comm (a x : ℝ) : clip a x = clip x a := by
  rw [clip, clip, add_comm, abs_sub_comm]

lemma clip_zero (a : ℝ) : clip a 0 = 0 := by simp [clip]

lemma clip_neg (a x : ℝ) : clip a (-x) = -clip a x := by
  rw [clip, clip, sub_neg_eq_add, ← sub_eq_add_neg]
  linarith

lemma clip_neg_left (a x : ℝ) : clip (-a) x = -clip a x := by
  rw [clip_comm, clip_neg, clip_comm]

lemma clip_scale {s : ℝ} (hs : 0 ≤ s) (a x : ℝ) :
    clip (s*a) (s*x) = s * clip a x := by
  rw [clip, clip, ← mul_add, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hs]
  ring

lemma clip_sub_le (a x y : ℝ) : |clip a x - clip a y| ≤ |x-y| := by
  have h₁ := abs_le.mp (abs_abs_sub_abs_le_abs_sub (a+x) (a+y))
  have h₂ := abs_le.mp (abs_abs_sub_abs_le_abs_sub (a-y) (a-x))
  rw [show a+x-(a+y)=x-y by ring] at h₁
  rw [show a-y-(a-x)=x-y by ring] at h₂
  rw [clip, clip, abs_le]
  constructor <;> linarith

lemma clip_sub_left_le (a b x : ℝ) : |clip a x - clip b x| ≤ |a-b| := by
  rw [clip_comm a, clip_comm b]
  exact clip_sub_le ..

lemma clip_le (a x : ℝ) : |clip a x| ≤ |x| := by
  simpa [clip_zero] using clip_sub_le a x 0

lemma clip_le_left (a x : ℝ) : |clip a x| ≤ |a| := by
  rw [clip_comm]; exact clip_le ..

lemma clip_of_abs_le {a x : ℝ} (h : |x| ≤ a) : clip a x = x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [clip, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  ring

lemma clip_eq_min_max {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : clip a x = min a (max (-a) x) := by
  unfold clip
  rw [abs_eq_max_neg, abs_eq_max_neg]
  grind

lemma clip_wave (a x y : ℝ) :
    clip (a+y) x + clip (a-y) x = clip a (x+y) + clip a (x-y) := by
  unfold clip
  ring_nf

lemma continuous_clip : Continuous fun p : ℝ × ℝ => clip p.1 p.2 := by
  unfold clip; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; fun_prop)

lemma measurable_clip : Measurable fun p : ℝ × ℝ => clip p.1 p.2 :=
  continuous_clip.measurable

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Cell.Tests




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

namespace Palette

variable (P : Palette) (X : ℝ)

variable (R : Tracks S θ) (χ : Color)

end Palette

variable (S θ)

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Heat.Pair




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

lemma continuous_phase : Continuous phase := by unfold phase; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; fun_prop)
lemma measurable_phase : Measurable phase := continuous_phase.measurable

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

lemma gauss_phase (t : ℝ) : ∫ x, phase (t*x) ∂gauss = exp (-t^2) := by
  unfold phase
  push_cast
  rw [← charFun_apply_real, gauss, ProbabilityTheory.charFun_gaussianReal]
  push_cast
  ring_nf

def char₂ (μ : Measure (ℝ × ℝ)) (s t : ℝ) : ℂ :=
  ∫ z, phase (s * z.1 + t * z.2) ∂μ

lemma char₂_ext {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s t, char₂ μ s t = char₂ ν s t) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  have heq (z : ℝ × ℝ) : L z = L (1,0) * z.1 + L (0,1) * z.2 := calc
    _ = L (z.1 • (1,0) + z.2 • (0,1)) := by congr; ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [charFunDual_apply, charFunDual_apply]
  -- avoid recursive simp rule
  generalize L (1,0) = s, L (0,1) = t at heq
  simp_rw [heq]
  exact h s t

lemma char₂_map {α : Type*} [MeasurableSpace α] {f : α → ℝ × ℝ}
    (hf : Measurable f) (μ : Measure α) (s t : ℝ) :
    char₂ (μ.map f) s t = ∫ x, phase (s * (f x).1 + t * (f x).2) ∂μ :=
  integral_map hf.aemeasurable (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; fun_prop))

lemma mp_swap {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ s t, char₂ μ s t = char₂ μ t s) : MeasurePreserving Prod.swap μ μ := by
  refine ⟨by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; fun_prop), char₂_ext fun s t => ?_⟩
  rw [char₂_map (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; fun_prop)), h, char₂]
  simp only [Prod.fst_swap, Prod.snd_swap]
  simp_rw [add_comm (s * _)]

lemma gauss_prod_char (s t : ℝ) :
    char₂ (gauss.prod gauss) s t = exp (-(s^2 + t^2)) := by
  unfold char₂
  simp_rw [phase_add]
  rw [integral_prod_mul (fun x => phase (s*x)) (fun y => phase (t*y)),
    gauss_phase, gauss_phase, ← Complex.ofReal_mul, ← exp_add]
  ring_nf

lemma measurable_pairAt (θ : ℝ) : Measurable (pairAt θ) := by
  unfold pairAt; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; fun_prop)

instance (θ : ℝ) : IsProbabilityMeasure (pair θ) := by
  unfold pair
  infer_instance

lemma pair_mp (θ : ℝ) : MeasurePreserving (pairAt θ) (gauss.prod gauss) (pair θ) :=
  ⟨by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; fun_prop), rfl⟩

lemma pair_char (θ s t : ℝ) :
    char₂ (pair θ) s t = exp (-(s^2 + t^2 + 2 * cos θ * s * t)) := by
  rw [pair, char₂_map (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; fun_prop))]
  calc
    _ = char₂ (gauss.prod gauss) (s + t * cos θ) (t * sin θ) := by
      unfold char₂ pairAt
      congr 1
      funext z
      congr 1
      dsimp
      ring
    _ = _ := by
      rw [gauss_prod_char]
      congr 2
      linear_combination -(t^2) * sin_sq_add_cos_sq θ

lemma pair_swap (θ : ℝ) : MeasurePreserving Prod.swap (pair θ) (pair θ) := by
  apply mp_swap
  intro s t
  rw [pair_char, pair_char]
  ring_nf

lemma pair_fst (θ : ℝ) : MeasurePreserving Prod.fst (pair θ) gauss := by
  refine ⟨by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; fun_prop), ?_⟩
  rw [pair, Measure.map_map (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; fun_prop)) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; fun_prop))]
  exact measurePreserving_fst.map_eq

lemma pair_snd (θ : ℝ) : MeasurePreserving Prod.snd (pair θ) gauss :=
  (pair_fst θ).comp (pair_swap θ)

/-- Normalize after adding noise to second coordinate. -/
def heatPair (θ t u : ℝ) : Measure (ℝ × ℝ) :=
  (gauss.prod (pair θ)).map fun p =>
    (p.2.1, (p.2.2 + t * p.1) / u)

instance (θ t u : ℝ) : IsProbabilityMeasure (heatPair θ t u) := by
  unfold heatPair
  infer_instance

lemma heatPair_char (θ : ℝ) {t u : ℝ} (hu : u^2 = 1 + t^2) (a b : ℝ) :
    char₂ (heatPair θ t u) a b = exp (-(a^2+b^2+2 * cos θ * a * b / u)) := by
  have hu' : u ≠ 0 := by intro h; rw [h] at hu; nlinarith
  rw [heatPair, char₂_map (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; fun_prop))]
  calc
    _ = (∫ x, phase (b*t/u * x) ∂gauss) * char₂ (pair θ) a (b/u) := by
      rw [char₂, ← integral_prod_mul]
      congr 1
      funext z
      rw [← phase_add]
      congr 1
      ring
    _ = _ := by
      rw [gauss_phase, pair_char, ← Complex.ofReal_mul, ← exp_add]
      congr 2
      field_simp
      linear_combination b^2 * hu

lemma heatPair_swap (θ : ℝ) {t u : ℝ} (hu : u^2 = 1 + t^2) :
    MeasurePreserving Prod.swap (heatPair θ t u) (heatPair θ t u) := by
  apply mp_swap
  intro a b
  rw [heatPair_char θ hu, heatPair_char θ hu]
  ring_nf

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Heat.Cov




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


lemma clip_prod_le (a b x y : ℝ) :
    |clip a x * clip b y| ≤ |a| * |b| := by
  rw [abs_mul]; gcongr 1 <;> exact clip_le_left ..

lemma clip_prod_int {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] (a b : ℝ) :
    Integrable (fun z => clip a z.1 * clip b z.2) μ :=
  intable_c (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; fun_prop)) _ (fun _ => clip_prod_le ..)

lemma clipCov_comm (θ a b : ℝ) : clipCov θ a b = clipCov θ b a := by
  unfold clipCov
  rw [← int_map (pair_swap θ) (fun z => clip a z.1 * clip b z.2) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; fun_prop))]
  simp [mul_comm]

lemma clipCov_neg_left (θ a b : ℝ) : clipCov θ (-a) b = -clipCov θ a b := by
  simp [clipCov, clip_neg_left, integral_neg]

lemma clipCov_neg_right (θ a b : ℝ) : clipCov θ a (-b) = -clipCov θ a b := by
  simp [clipCov, clip_neg_left, integral_neg]

lemma clipCov_le (θ a b : ℝ) : |clipCov θ a b| ≤ 2 := by
  have ix : Integrable (fun z => z.1^2) (pair θ) :=
    (pair_fst θ).integrable_comp_of_integrable gauss_intable_sq
  have iy : Integrable (fun z => z.2^2) (pair θ) :=
    (pair_snd θ).integrable_comp_of_integrable gauss_intable_sq
  apply abs_int_bound (fun z => (z.1^2 + z.2^2)/2) ((ix.add iy).div_const 2)
  · intro z
    rw [abs_mul]
    apply (mul_le_mul (clip_le _ _) (clip_le _ _) (abs_nonneg _) (abs_nonneg _)).trans
    linarith only [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2]
  · rw [integral_div, integral_add ix iy,
      int_map (pair_fst θ) (fun x => x^2) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; fun_prop)),
      int_map (pair_snd θ) (fun x => x^2) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; fun_prop)), gauss_sq]
    norm_num

lemma clipCov_sub_left (θ a b c : ℝ) :
    |clipCov θ a b - clipCov θ c b| ≤ |a-c| * 2 := by
  rw [clipCov, clipCov, ← integral_sub (clip_prod_int ..) (clip_prod_int ..)]
  apply abs_int_bound (fun z => |a-c| * |z.2|) <|
    ((pair_snd θ).integrable_comp_of_integrable gauss_intable.abs).const_mul _
  · intro z
    rw [← sub_mul, abs_mul]
    exact mul_le_mul (clip_sub_left_le ..) (clip_le ..) (abs_nonneg _) (abs_nonneg _)
  · rw [integral_const_mul, int_map (pair_snd θ) abs (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; fun_prop))]
    gcongr
    exact gauss_abs

lemma clipCov_sub (θ a b c d : ℝ) :
    |clipCov θ a b - clipCov θ c d| ≤ 2 * (|a-c| + |b-d|) := by
  rw [mul_comm, add_mul]
  apply (abs_sub_le _ (clipCov θ c b) _).trans
  apply add_le_add (clipCov_sub_left ..)
  rw [clipCov_comm θ c b, clipCov_comm θ c d]
  exact clipCov_sub_left ..

lemma continuous_clipCov (θ : ℝ) :
    Continuous fun p : ℝ × ℝ => clipCov θ p.1 p.2 := by
  apply LipschitzWith.continuous (K := 4)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  norm_num
  exact (clipCov_sub ..).trans (by
    linarith only [le_max_left |x.1-y.1| |x.2-y.2|, le_max_right |x.1-y.1| |x.2-y.2|])

lemma measurable_clipCov (θ : ℝ) :
    Measurable fun p : ℝ × ℝ => clipCov θ p.1 p.2 :=
  (continuous_clipCov θ).measurable

/-- Regression of a clip against the coordinate, normalized. -/
def gain (a : ℝ) : ℝ := (∫ x, x * clip a x ∂gauss) / 2

private lemma x_clip_int (a : ℝ) : Integrable (fun x => x * clip a x) gauss := by
  apply intable_of_bound (fun x => x^2) gauss_intable_sq (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop))
  intro x
  rw [abs_mul, ← sq_abs, sq]
  gcongr 1
  exact clip_le ..

lemma gain_sub_one {a : ℝ} (ha : 0 ≤ a) :
    |gain a - 1| ≤ 64 * exp (-(a^2/16)) := by
  have h : |∫ x, x * clip a x - x^2 ∂gauss| ≤ 128 * exp (-(a^2/16)) := by
    apply gauss_product_tail (MeasurePreserving.id _) (MeasurePreserving.id _) ha
    · intro x
      apply (abs_sub _ _).trans
      rw [abs_mul, sq, abs_mul, two_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (clip_le ..) (abs_nonneg x)) le_rfl
    · intro x (hx : |x| ≤ a)
      rw [clip_of_abs_le hx, sq, sub_self]
  rw [integral_sub (x_clip_int _) gauss_intable_sq, gauss_sq, abs_le] at h
  rw [gain, abs_le]
  constructor <;> linarith

lemma clip_regression (θ a : ℝ) :
    ∫ z, z.2 * clip a z.1 ∂pair θ = 2 * cos θ * gain a := by
  rw [← int_map (pair_mp θ) (fun z => z.2 * clip a z.1) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop))]
  have heq (z : ℝ × ℝ) :
      (pairAt θ z).2 * clip a (pairAt θ z).1 =
      cos θ * (z.1 * clip a z.1) + sin θ * (clip a z.1 * z.2) := by
    simp only [pairAt]; ring
  simp_rw [heq]
  have hi : Integrable (clip a) gauss := intable_c (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop)) _ (clip_le_left a)
  rw [integral_add, integral_const_mul, integral_const_mul,
    integral_fun_fst (fun x => x * clip a x), probReal_univ, one_smul,
    integral_prod_mul (clip a) (fun x => x), gauss_mean, gain]
  · ring
  · exact ((x_clip_int a).comp_fst gauss).const_mul _
  · exact (hi.mul_prod gauss_intable).const_mul _

lemma clipCov_tail (θ : ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    |clipCov θ a b - 2 * cos θ * gain b| ≤ 128 * exp (-(a^2/16)) := by
  rw [← clip_regression,
    ← int_map (pair_swap θ) (fun z => z.2 * clip b z.1) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop))]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [clipCov, ← integral_sub (clip_prod_int ..)]
  · apply gauss_product_tail (pair_fst θ) (pair_snd θ) ha
    · intro z
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, two_mul]
      gcongr 2 <;> exact clip_le ..
    · intro z hz
      rw [clip_of_abs_le hz, sub_self]
  · apply intable_of_bound (fun z => |z.1| * |b|)
      (((pair_fst θ).integrable_comp_of_integrable gauss_intable.abs).mul_const _)
      (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop))
    intro z
    rw [abs_mul]
    gcongr 1
    exact clip_le_left ..

private lemma symmetry {f g : ℝ → ℝ}
    (hf : Integrable f gauss) (hg : Integrable g gauss)
    (h : ∀ x, f x + f (-x) = g x + g (-x)) :
    ∫ x, f x ∂gauss = ∫ x, g x ∂gauss := by
  have heq : ∫ x, f x + f (-x) ∂gauss = ∫ x, g x + g (-x) ∂gauss := by simp_rw [h]
  rw [integral_add hf, integral_add hg,
    int_map gauss_neg f hf.aestronglyMeasurable,
    int_map gauss_neg g hg.aestronglyMeasurable] at heq
  · linarith
  · exact gauss_neg.integrable_comp_of_integrable hg
  · exact gauss_neg.integrable_comp_of_integrable hf

private lemma clipCov_heat_single (θ a b t : ℝ) {u : ℝ} (hu : 0 < u) :
    ∫ x, clipCov θ a (u*b + t*x) ∂gauss =
      u * ∫ z, clip a z.1 * clip b z.2 ∂heatPair θ t u := by
  let G (x : ℝ) (z : ℝ × ℝ) := clip a z.1 * clip (u*b) (z.2 + t*x)
  have hG (x : ℝ) : Integrable (G x) (pair θ) :=
    intable_c (by unfold G; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop)) _ (fun _ => clip_prod_le ..)
  have hG' : Integrable (Function.uncurry G) (gauss.prod (pair θ)) :=
    intable_c (by unfold Function.uncurry G; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop)) _ (fun _ => clip_prod_le ..)
  calc
    _ = ∫ x, ∫ z, G x z ∂pair θ ∂gauss := by
      apply symmetry (intable_c (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop)) _ (fun _ => clipCov_le ..))
        hG'.integral_prod_left
      intro x
      simp only [Function.uncurry_apply_pair]
      rw [clipCov, clipCov, ← integral_add (clip_prod_int ..) (clip_prod_int ..),
        ← integral_add (hG _) (hG _)]
      congr 1
      funext z
      unfold G
      rw [← mul_add, ← mul_add, mul_neg, ← sub_eq_add_neg, clip_wave]
      rfl
    _ = _ := by
      rw [heatPair, integral_map (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop)) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop)),
        ← integral_const_mul, integral_integral hG']
      congr 1
      funext p
      dsimp
      rw [mul_left_comm u, ← clip_scale hu.le, mul_div_cancel₀ _ hu.ne']

/-- Move Gaussian noise on one clip radius to noise on the other.
In doing so the radii are rescaled reciprocally. -/
lemma clipCov_heat (θ a b t : ℝ) {u : ℝ} (hu : 0 < u) (hu' : u^2 = 1 + t^2) :
    ∫ x, clipCov θ a (u*b + t*x) ∂gauss =
      ∫ x, clipCov θ (u*a + t*x) b ∂gauss := by
  simp_rw [show ∀ c, clipCov θ c b = clipCov θ b c from (clipCov_comm θ · b)]
  rw [clipCov_heat_single _ _ _ _ hu, clipCov_heat_single _ _ _ _ hu,
    ← int_map (heatPair_swap θ hu') (fun z => clip a z.1 * clip b z.2) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop))]
  simp [mul_comm]

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Heat.Mixed




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


variable (S : Set Nat.Primes)

lemma mass_nonneg (d : ℝ) : 0 ≤ mass S d := Finset.sum_nonneg fun _ _ => (weight_pos _).le

lemma kernel_sub (f g : PPIdx → ℝ) (d : ℝ) :
    kernel S f d - kernel S g d = kernel S (fun q => f q - g q) d := by
  simp [kernel, mul_sub, Finset.sum_sub_distrib]

lemma kernel_mul (f : PPIdx → ℝ) (a d : ℝ) :
    kernel S f d * a = kernel S (fun q => f q * a) d := by
  simp [kernel, Finset.sum_mul, mul_assoc]

lemma kernel_bound {f : PPIdx → ℝ} {d B : ℝ} (h : ∀ q, |f q| ≤ B) :
    |kernel S f d| ≤ mass S d * B := by
  rw [mass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [abs_mul, abs_of_nonneg (mul_nonneg (weight_pos _).le (tent_nonneg _))]
  exact mul_le_mul (mul_le_of_le_one_right (weight_pos _).le
    ((tent_le _).trans (by linarith [width_lt_half]))) (h q) (abs_nonneg _) (weight_pos _).le

lemma tent_lip (x y : ℝ) : |tent x - tent y| ≤ |x - y| := by
  have := abs_le.mp (abs_abs_sub_abs_le_abs_sub x y)
  unfold tent
  rw [abs_le]
  grind [abs_nonneg]

lemma kernel_lip {f : PPIdx → ℝ} {d d' B : ℝ} (h : ∀ q, |f q| ≤ B)
    (hd : |d-d'| ≤ 1/2) :
    |kernel S f d - kernel S f d'| ≤ mass S d' * (|d-d'| * B) := by
  rw [kernel_eq_near S f hd, kernel, ← Finset.sum_sub_distrib, mass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [← sub_mul, ← mul_sub, mul_assoc, abs_mul, abs_of_pos (weight_pos _), abs_mul]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _).le
  exact mul_le_mul ((tent_lip ..).trans (by rw [sub_sub_sub_cancel_right]))
    (h q) (abs_nonneg _) (abs_nonneg _)

lemma int_kernel {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → PPIdx → ℝ} (h : ∀ q, Integrable (fun x => f x q) μ) (d : ℝ) :
    ∫ x, kernel S (f x) d ∂μ = kernel S (fun q => ∫ x, f x q ∂μ) d := by
  unfold kernel
  rw [integral_finsetSum _ (fun q _ => (h q).const_mul _)]
  simp_rw [integral_const_mul]

variable (θ : Nat.Primes → ℝ)

lemma mixed_bound (d a b : ℝ) : |mixed S θ d a b| ≤ mass S d * 2 :=
  kernel_bound S (fun _ => clipCov_le ..)

lemma K_bound (d : ℝ) : |K S θ d| ≤ mass S d * 2 := by
  apply kernel_bound
  intro q
  rw [abs_mul, abs_of_pos (by norm_num)]
  exact mul_le_of_le_one_right (by norm_num) (abs_cos_le_one _)

lemma mixed_sub (d a b c e : ℝ) :
    |mixed S θ d a b - mixed S θ d c e| ≤ mass S d * (2 * (|a-c| + |b-e|)) := by
  rw [mixed, mixed, kernel_sub]
  exact kernel_bound S (fun q => clipCov_sub ..)

lemma mixed_lip {d d' : ℝ} (hd : |d-d'| ≤ 1/2) (a b : ℝ) :
    |mixed S θ d a b - mixed S θ d' a b| ≤ mass S d' * (|d-d'| * 2) :=
  kernel_lip S (fun _ => clipCov_le ..) hd

lemma mixed_comm (d a b : ℝ) : mixed S θ d a b = mixed S θ d b a := by
  unfold mixed
  simp_rw [clipCov_comm _ a b]

lemma mixed_neg_left (d a b : ℝ) : mixed S θ d (-a) b = -mixed S θ d a b := by
  simp [mixed, kernel, clipCov_neg_left]

lemma mixed_neg_right (d a b : ℝ) : mixed S θ d a (-b) = -mixed S θ d a b := by
  simp [mixed, kernel, clipCov_neg_right]

lemma abs_mixed_abs (d a b : ℝ) :
    |mixed S θ d (abs a) (abs b)| = |mixed S θ d a b| := by
  rcases abs_cases a with h|h <;> rcases abs_cases b with k|k <;>
    simp [h.1, k.1, mixed_neg_left, mixed_neg_right]

lemma continuous_mixed :
    Continuous fun p : ℝ × ℝ × ℝ => mixed S θ p.1 p.2.1 p.2.2 := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine ContinuousAt.congr (f := fun x : ℝ × ℝ × ℝ =>
    ∑ q ∈ patch S p.1, weight q * tent (x.1 - shift q) *
      clipCov (ppAngle θ q) x.2.1 x.2.2) ?_ ?_
  · unfold tent
    (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop)
  · have hf : ContinuousAt Prod.fst p := by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; fun_prop)
    filter_upwards [hf.eventually (Metric.ball_mem_nhds _ (show (0:ℝ)<1/2 by norm_num))]
      with x hx
    rw [Real.dist_eq] at hx
    exact (kernel_eq_near S _ hx.le).symm

lemma measurable_mixed :
    Measurable fun p : ℝ × ℝ × ℝ => mixed S θ p.1 p.2.1 p.2.2 :=
  (continuous_mixed S θ).measurable

lemma mixed_tail (d : ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    |mixed S θ d a b - K S θ d * gain b| ≤ mass S d * (128 * exp (-(a^2/16))) := by
  rw [mixed, K, kernel_mul, kernel_sub]
  exact kernel_bound S (fun q => clipCov_tail _ ha _)

lemma mixed_sub_K (d : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |mixed S θ d a b - K S θ d| ≤
      mass S d * (128 * exp (-(a^2/16))) + |K S θ d| * (64 * exp (-(b^2/16))) := by
  apply (abs_sub_le _ (K S θ d * gain b) _).trans
  apply add_le_add (mixed_tail _ _ _ ha _)
  rw [← mul_sub_one, abs_mul]
  exact mul_le_mul_of_nonneg_left (gain_sub_one hb) (abs_nonneg _)

lemma mixed_heat (d a b t : ℝ) {u : ℝ} (hu : 0 < u) (hu' : u^2 = 1 + t^2) :
    ∫ x, mixed S θ d a (u*b + t*x) ∂gauss =
      ∫ x, mixed S θ d (u*a + t*x) b ∂gauss := by
  unfold mixed
  rw [int_kernel, int_kernel]
  · simp_rw [clipCov_heat _ _ _ _ hu hu']
  all_goals
    intro q
    exact intable_c (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; fun_prop)) _ (fun _ => clipCov_le ..)

lemma MixedPoly.poly_K {S θ} (h : MixedPoly S θ) : polyBound (K S θ) := by
  obtain ⟨C,n,hC,h⟩ := h
  exact ⟨C,n,hC,fun d hd => (h d hd).1⟩

lemma mixed_extrapolate {d B : ℝ} (hd : 0 ≤ d)
    (h : ∀ a ∈ Set.Icc 0 d, ∀ b ∈ Set.Icc 0 d, |mixed S θ d a b| ≤ B) :
    MixedBound S θ d (B + 512 * mass S d * exp (-(d^2/16))) := by
  have hp := mass_nonneg S d
  constructor
  · have htri (x y : ℝ) : |y| ≤ |x| + |x-y| := by
      simpa using abs_sub x (x-y)
    apply (htri (mixed S θ d d d) _).trans
    apply add_le_add (h d ⟨hd,le_rfl⟩ d ⟨hd,le_rfl⟩)
    apply (mixed_sub_K S θ d hd hd).trans
    have := mul_le_mul_of_nonneg_right (K_bound S θ d) (exp_pos (-(d^2/16))).le
    linarith [mul_nonneg hp (exp_pos (-(d^2/16))).le]
  intro a b
  rw [← abs_mixed_abs]
  have hm (x : ℝ) : min |x| d ∈ Set.Icc 0 d := ⟨le_min (abs_nonneg _) hd, min_le_right ..⟩
  have hone (x y : ℝ) :
      |mixed S θ d (abs x) y| ≤
      |mixed S θ d (min (abs x) d) y| + 256 * mass S d * exp (-(d^2/16)) := by
    rcases le_total |x| d with hx|hx
    · rw [min_eq_left hx]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right hx]
    have hx' := (mixed_tail S θ d (abs_nonneg x) y).trans
      (show _ ≤ mass S d * (128 * exp (-(d^2/16))) by gcongr)
    rw [abs_le]
    constructor <;> linarith only [
      abs_le.mp hx', abs_le.mp (mixed_tail S θ d hd y),
      abs_le.mp (le_refl |mixed S θ d d y|)]
  apply (hone a _).trans
  rw [mixed_comm]
  linarith only [hone b (min |a| d), h _ (hm b) _ (hm a)]

lemma MixedBound.mono {S θ d B B'} (h : MixedBound S θ d B) (hh : B ≤ B') :
    MixedBound S θ d B' :=
  ⟨h.1.trans hh, fun a b => (h.2 a b).trans hh⟩

lemma mixedPoly_of_eventually (hf : KernelFacts S) {C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (h : ∀ᶠ d in atTop, ∀ a ∈ Set.Icc 0 d, ∀ b ∈ Set.Icc 0 d,
      |mixed S θ d a b| ≤ C * (1+d)^n) : MixedPoly S θ := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  obtain ⟨M,hM,hM'⟩ := hf.patch_mass
  change ∀ d, mass S d ≤ _ at hM'
  refine ⟨C + 512*M*exp 1 + M*exp (T/2)*2, n, by positivity, fun d hd => ?_⟩
  have hp : 1 ≤ (1+d)^n := one_le_pow₀ (by linarith)
  rcases le_total T d with ht|ht
  · apply (mixed_extrapolate _ _ hd (hT d ht)).mono
    rw [add_mul]
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [add_mul]
    gcongr 1
    calc
      _ ≤ 512 * (M * exp (d/2)) * exp (-(d^2/16)) := by gcongr; exact hM' _
      _ = 512 * M * exp (d/2 + -(d^2/16)) := by rw [exp_add]; ring
      _ ≤ 512 * M * exp 1 := by gcongr; linarith [sq_nonneg (d-4)]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp
  · apply MixedBound.mono ⟨K_bound .., mixed_bound S θ d⟩
    rw [add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (le_mul_of_one_le_right (by positivity) hp)
    gcongr
    exact (hM' d).trans (by gcongr)

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Cell.Profile




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


lemma bank_nonneg (X : ℝ) : 0 ≤ bank X := by unfold bank; positivity

lemma jitter_pos (X : ℝ) : 0 < jitter X := by unfold jitter; positivity

lemma jitWeight_nonneg (X : ℝ) : 0 ≤ jitWeight X := by unfold jitWeight; positivity

namespace Palette

variable (P : Palette) (X : ℝ)

abbrev two := P.law.prod P.law

lemma swap : MeasurePreserving Prod.swap P.two P.two := ⟨by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; fun_prop), Measure.prod_swap⟩

lemma meas_b : Measurable (P.b X) := by unfold b; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; fun_prop)
lemma meas_fb : Measurable (P.fb X) := by unfold fb; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; fun_prop)
lemma meas_ff : Measurable P.ff := by unfold ff; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; fun_prop)

lemma ff_pos (a : Two) : 0 < P.ff a := mul_pos (P.f_pos _) (P.f_pos _)
lemma ff_int : Integrable P.ff P.two :=
  let i : Integrable (fun a : Style => P.f a.1) P.law :=
    measurePreserving_fst.integrable_comp_of_integrable P.intable_f
  i.mul_prod i

lemma ff_le (a : Two) : P.ff a ≤ 2*2 :=
  mul_le_mul (P.f_le _) (P.f_le _) (P.f_pos _).le (by norm_num)

lemma int_ff : ∫ a, P.ff a ∂P.two = 1 := by
  unfold ff
  rw [integral_prod_mul (fun a : Style => P.f a.1) (fun a : Style => P.f a.1),
    law_f, one_mul]

lemma abs_weighted {F : Two → ℝ} {B : ℝ} (h : ∀ a, |F a| ≤ B) :
    |∫ a, P.ff a * F a ∂P.two| ≤ B := by
  apply abs_int_bound (fun a => P.ff a * B) (P.ff_int.mul_const B)
  · intro a
    rw [abs_mul, abs_of_pos (P.ff_pos _)]
    exact mul_le_mul_of_nonneg_left (h a) (P.ff_pos _).le
  · rw [integral_mul_const, int_ff, one_mul]

lemma intable_weighted {F : Two → ℝ} (hm : Measurable F) {B : ℝ} (h : ∀ a, |F a| ≤ B) :
    Integrable (fun a => P.ff a * F a) P.two := by
  apply intable_of_bound _ (P.ff_int.mul_const B)
    (P.meas_ff.mul hm).aestronglyMeasurable
  intro a
  rw [Pi.mul_apply, abs_mul, abs_of_pos (P.ff_pos _)]
  exact mul_le_mul_of_nonneg_left (h _) (P.ff_pos _).le

lemma b_nonneg (a : Style) : 0 ≤ P.b X a :=
  mul_nonneg (bank_nonneg _) (zero_le_one.trans (P.z_lower _))

lemma abs_b (a : Style) : |P.b X a| ≤ bank X * 2 := by
  rw [abs_of_nonneg (P.b_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (P.z_le _) (bank_nonneg _)

lemma abs_fb (a : Style) : |P.fb X a| ≤ 2 * (bank X * 2) := by
  rw [fb, abs_mul, abs_of_pos (P.f_pos _)]
  exact mul_le_mul (P.f_le _) (P.abs_b _ _) (abs_nonneg _) (by norm_num)

lemma fb_int : Integrable (P.fb X) P.law :=
  intable_c (P.meas_fb X).aestronglyMeasurable _ (P.abs_fb X)

def bankAvg := ∫ a, P.fb X a ∂P.law
def zCoeff := P.bankAvg X ^ 2

lemma zCoeff_le : |P.zCoeff X| ≤ (2 * (bank X * 2))^2 := by
  rw [zCoeff, abs_pow]
  gcongr
  exact abs_int_le (P.abs_fb X)

def covAvg (φ t : ℝ) :=
  ∫ a, P.ff a * clipCov φ (P.C a.1 / t) (P.C a.2 / t) ∂P.two

lemma intable_cov (φ t : ℝ) :
    Integrable (fun a => P.ff a * clipCov φ (P.C a.1 / t) (P.C a.2 / t)) P.two :=
  P.intable_weighted (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; fun_prop)) (fun _ => clipCov_le ..)

lemma covAvg_le (φ t : ℝ) : |P.covAvg φ t| ≤ 2 :=
  P.abs_weighted (fun _ => clipCov_le ..)

variable (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)

def mixedAvg (t d : ℝ) :=
  kernel S (fun q => P.covAvg (ppAngle θ q) t) d

lemma cont_mixedAvg (t : ℝ) : Continuous (P.mixedAvg S θ t) := continuous_kernel ..

lemma mixedAvg_le (t d : ℝ) : |P.mixedAvg S θ t d| ≤ mass S d * 2 :=
  kernel_bound S (fun _ => P.covAvg_le ..)

lemma mixedAvg_lip (t : ℝ) {d d' : ℝ} (hd : |d-d'| ≤ 1/2) :
    |P.mixedAvg S θ t d - P.mixedAvg S θ t d'| ≤ mass S d' * (|d-d'| * 2) :=
  kernel_lip S (fun _ => P.covAvg_le ..) hd

lemma mixedAvg_int (t d : ℝ) :
    P.mixedAvg S θ t d =
      ∫ a, P.ff a * mixed S θ d (P.C a.1 / t) (P.C a.2 / t) ∂P.two := by
  rw [mixedAvg]
  unfold covAvg
  rw [← int_kernel S (f := fun a q => P.ff a *
    clipCov (ppAngle θ q) (P.C a.1 / t) (P.C a.2 / t)) (fun q => P.intable_cov _ _)]
  apply integral_congr_ae
  exact .of_forall fun a => by
    dsimp only
    rw [mul_comm (P.ff a) (mixed ..), mixed, kernel_mul]
    simp_rw [mul_comm (P.ff a)]

lemma mixedAvg_bound (t : ℝ) {d B : ℝ} (h : MixedBound S θ d B) :
    |P.mixedAvg S θ t d| ≤ B := by
  rw [mixedAvg_int]
  exact P.abs_weighted fun _ => h.2 ..

def scalar (d : ℝ) :=
  P.zCoeff X * Z S d + jitWeight X * P.mixedAvg S θ (jitter X) d

def angular (χ : Color) (d : ℝ) :=
  P.mixedAvg S (colored θ χ) 1 d

def cellAvg (χ : Color) (i d : ℝ) :=
  P.scalar X S θ d + i * P.angular S θ χ d

def echoAvg (χ : Color) (ζ g i d : ℝ) :=
  P.cellAvg X S θ χ i d + exp (-g/2) * (
    P.cellAvg X S θ χ (ζ*i) (g+d) +
    P.cellAvg X S θ χ (ζ*i) (g-d))

end Palette

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Rail.Gaussian




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


lemma denseAngle {θ : ℝ} (h : Irrational (θ / π)) :
    DenseRange (fun n : ℕ => n • (θ : Angle)) := by
  have : Fact (0 < 2*π) := ⟨by positivity⟩
  change DenseRange (fun n : ℕ => n • (θ : AddCircle (2*π)))
  apply denseRange_zsmul_iff_nsmul.mp
  apply AddCircle.denseRange_zsmul_coe_iff.mpr
  rw [mul_comm, ← div_div]
  exact_mod_cast h.div_natCast (by decide : 2 ≠ 0)

private lemma ext_angle {θ : ℝ} (h : Irrational (θ / π)) (μ ν : Measure RailPoint)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hchar : ∀ (n : ℕ) (a r : ℝ),
      ∫ z, phase (a*z.1 + r*(rot (n*θ) z.2).1) ∂μ =
      ∫ z, phase (a*z.1 + r*(rot (n*θ) z.2).1) ∂ν) :
    μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_apply, charFunDual_apply]
  let a := L (1,0,0)
  let b : ℂ := ⟨L (0,1,0), L (0,0,1)⟩
  let v (φ : Angle) (z : RailPoint) :=
    a*z.1 + ‖b‖*(φ.cos*z.2.1 + φ.sin*z.2.2)
  have eq (z : RailPoint) : L z = v b.arg z := calc
    _ = L (z.1 • (1,0,0) + z.2.1 • (0,1,0) + z.2.2 • (0,0,1)) := by
      congr; ext <;> simp
    _ = _ := by
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      simp [v, mul_add, ← mul_assoc, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      simp only [a, b]
      ring
  simp_rw [eq]
  let I (ρ : Measure RailPoint) (φ : Angle) := ∫ z, phase (v φ z) ∂ρ
  have hc := Angle.continuous_cos
  have hs := Angle.continuous_sin
  have cont (ρ : Measure RailPoint) [IsFiniteMeasure ρ] : Continuous (I ρ) :=
    continuous_of_dominated (by unfold v; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; fun_prop))
      (fun _ => .of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
      (integrable_const _) (.of_forall fun _ => by unfold v; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; fun_prop))
  refine (denseAngle h).induction_on (p := fun φ => I μ φ = I ν φ)
    b.arg (isClosed_eq (cont _) (cont _)) ?_
  intro n
  rw [← Angle.coe_nsmul, nsmul_eq_mul]
  exact hchar n a ‖b‖

lemma Rail.strip_gaussian {d θ : ℝ} (R : Rail d θ) (hirr : Irrational (θ / π))
    {s : Set ℝ} (hs : MeasurableSet s) (hf : volume s ≠ ⊤) :
    R.strip s = (volume.restrict s).prod (gauss.prod gauss) := by
  have := isFiniteMeasure_restrict.mpr hf
  have := R.strip_finite hs hf
  apply ext_angle hirr
  intro n a r
  let g := fun z : ℝ × ℝ => phase (a*z.1 + r*z.2)
  have gm : Measurable g := by unfold g; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; fun_prop)
  exact (int_map (R.strip_rot hs n) g gm.aestronglyMeasurable).trans
    (int_map ((MeasurePreserving.id (volume.restrict s)).prod
      ((pair_snd (n*θ)).comp (pair_mp _))) g gm.aestronglyMeasurable).symm

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Echo.Angle




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


lemma TraceAngle.irrational {p : Nat.Primes} {θ : ℝ}
    (h : TraceAngle p θ) (hn : θ ≠ π/2) : Irrational (θ / π) := by
  rintro ⟨q, hq⟩
  have hi := (isIntegral_two_mul_cos_rat_mul_pi q).pow 2
  rw [hq, div_mul_cancel₀ _ pi_ne_zero] at hi
  have hp : (4:ℝ) < p.val := by exact_mod_cast h.large
  have hp' : (0:ℝ) < p.val := by linarith
  obtain ⟨a, ha⟩ := h.integral
  have heq : (2 * cos θ)^2 * p.val = (a:ℝ)^2 := by
    rw [← ha, mul_pow, mul_pow, mul_pow, sq_sqrt hp'.le]
    ring
  obtain ⟨k, hk⟩ := hi.exists_int_iff_exists_rat.mp ⟨(a:ℚ)^2 / p.val, by
    push_cast; exact ((eq_div_iff hp'.ne').mpr heq).symm⟩
  rw [← hk, mul_comm] at heq
  have hd : (p.val : ℤ) ∣ a :=
    (Nat.prime_iff_prime_int.mp p.property).dvd_of_dvd_pow (n := 2)
      ⟨k, by exact_mod_cast heq.symm⟩
  have hb : |(a:ℝ)| < p.val :=
    calc
      _ ≤ 2 * √(p.val : ℝ) := by
        rw [← ha, abs_mul, abs_of_pos (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
      _ < _ := by nlinarith [sq_sqrt hp'.le]
  have hd' : (p.val : ℤ) ∣ |a| := by
    rcases abs_cases a with h|h <;> simp [h.1, hd]
  have : a = 0 := abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt
    (abs_nonneg a) (by exact_mod_cast hb) hd')
  rw [this, Int.cast_zero] at ha
  apply hn
  apply injOn_cos h.mem ⟨by positivity, by linarith [pi_pos]⟩
  rw [cos_pi_div_two]
  exact (mul_eq_zero.mp ha).resolve_left (by positivity)

lemma TraceAngle.even_of_relation {p : Nat.Primes} {θ : ℝ}
    (h : TraceAngle p θ) {j k : ℤ} (he : j + k * (θ / π) = 0) : Even k := by
  by_cases hk : k = 0
  · simp [hk]
  have : θ = π/2 := by
    by_contra hn
    refine h.irrational hn ⟨-(j:ℚ) / k, ?_⟩
    push_cast
    exact (div_eq_iff (by exact_mod_cast hk)).mpr (by linarith)
  rw [this, show π/2/π = 1/2 by field_simp] at he
  exact ⟨-j, by exact_mod_cast (show (k:ℝ) = -j + -j by linarith)⟩

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Random




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


variable {ι : Type*} [Fintype ι]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

lemma mp_eval_pair {i j : ι} (h : i ≠ j) :
    MeasurePreserving (fun x => (x i, x j)) (Measure.pi μ) ((μ i).prod (μ j)) := by
  classical
  suffices ∀ P : ι → Prop, P i → ¬ P j →
      MeasurePreserving (fun x => (x i, x j)) (Measure.pi μ) ((μ i).prod (μ j))
    from this (i = ·) rfl h
  intro P hi hj
  exact ((measurePreserving_eval (fun k : {k // P k} => μ k) ⟨i, hi⟩).prod
    (measurePreserving_eval (fun k : {k // ¬ P k} => μ k) ⟨j, hj⟩)).comp
    (measurePreserving_piEquivPiSubtypeProd μ P)

lemma random_pairs {α : Type*} (s : Finset α) (i j : α → ι)
    (hne : ∀ a ∈ s, i a ≠ j a)
    (F : (a : α) → Ω (i a) × Ω (j a) → ℝ)
    (hf : ∀ a ∈ s, Integrable (F a) ((μ (i a)).prod (μ (j a))))
    {C : ℝ} (h : ∀ x : ∀ k, Ω k, ∑ a ∈ s, F a (x (i a), x (j a)) ≤ C) :
    ∑ a ∈ s, ∫ z, F a z ∂((μ (i a)).prod (μ (j a))) ≤ C := by
  have hi : ∀ a ∈ s, Integrable (fun x => F a (x (i a), x (j a))) (Measure.pi μ) :=
    fun a ha => (mp_eval_pair μ (hne a ha)).integrable_comp_of_integrable (hf a ha)
  calc
    _ = ∑ a ∈ s, ∫ x, F a (x (i a), x (j a)) ∂Measure.pi μ :=
      Finset.sum_congr rfl fun a ha =>
        (int_map (mp_eval_pair μ (hne a ha)) _ (hf a ha).aestronglyMeasurable).symm
    _ ≤ ∫ _, C ∂Measure.pi μ := by
      rw [← integral_finsetSum s hi]
      exact integral_mono (integrable_finsetSum _ hi) (integrable_const _) h
    _ = C := by simp

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Cell.Mean




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


/-- Mean obtained exactly by averaging finitely many translates. -/
inductive ShiftMean : (ℝ → ℝ) → ℝ → Prop
  | const (c) : ShiftMean (fun _ => c) c
  | step {f c} (d : ℝ) : ShiftMean (fun t => (f t + f (t+d)) / 2) c → ShiftMean f c

namespace ShiftMean

variable {f g : ℝ → ℝ} {c b : ℝ}

lemma of_eq (h : ∀ t, f t = c) : ShiftMean f c := by
  rw [show f = (fun _ => c) by ext; apply h]
  exact const c

lemma of_step (d : ℝ) (h : ∀ t, (f t + f (t+d))/2 = c) : ShiftMean f c :=
  step d (of_eq h)

lemma congr (h : ShiftMean f c) (he : ∀ t, g t = f t) : ShiftMean g c := funext he ▸ h

lemma le (h : ShiftMean f c) (hb : ∀ t, f t ≤ b) : c ≤ b := by
  induction h with
  | const => exact hb 0
  | step d _ ih => exact ih (fun t => by linarith [hb t, hb (t+d)])

lemma affine (h : ShiftMean f c) (a z : ℝ) :
    ShiftMean (fun t => z + a * f t) (z+a*c) := by
  induction h with
  | const => exact const _
  | step d _ ih => exact step d (ih.congr (by intro; ring))

lemma avg (h : ShiftMean f c) (d : ℝ) :
    ShiftMean (fun t => (f t + f (t+d))/2) c := by
  induction h with
  | const => exact of_eq (by intro; ring)
  | step e _ ih =>
      exact step e (ih.congr (by intro t; rw [add_right_comm t e d]; ring))

lemma add (h : ShiftMean f c) (k : ShiftMean g b) :
    ShiftMean (fun t => f t + g t) (c+b) := by
  induction h generalizing g with
  | const z => simpa using k.affine 1 z
  | step d _ ih => exact step d ((ih (k.avg d)).congr (by intro; ring))

lemma mul (h : ShiftMean f c) (a : ℝ) : ShiftMean (fun t => a * f t) (a*c) := by
  simpa using h.affine a 0

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, ShiftMean (f i) (c i)) :
    ShiftMean (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end ShiftMean

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Mean over a pair and translation parameter. -/
structure TwinMean (μ : Measure Ω) (f : ℝ → Ω × Ω → ℝ) (c : ℝ) : Prop where
  int : ∀ t, Integrable (f t) (μ.prod μ)
  mean : ShiftMean (fun t => ∫ a, f t a ∂μ.prod μ) c

namespace TwinMean

variable {μ : Measure Ω} {f g : ℝ → Ω × Ω → ℝ} {c b : ℝ}

lemma const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) : TwinMean μ (fun _ _ => c) c :=
  ⟨fun _ => integrable_const _, ShiftMean.of_eq (by simp)⟩

lemma add (h : TwinMean μ f c) (k : TwinMean μ g b) :
    TwinMean μ (fun t a => f t a + g t a) (c+b) :=
  ⟨fun t => (h.int t).add (k.int t),
    (h.mean.add k.mean).congr (fun _ => integral_add (h.int _) (k.int _))⟩

lemma mul (h : TwinMean μ f c) (w : ℝ) :
    TwinMean μ (fun t a => w * f t a) (w*c) :=
  ⟨fun t => (h.int t).const_mul _, (h.mean.mul w).congr (fun _ => integral_const_mul ..)⟩

lemma sub (h : TwinMean μ f c) (k : TwinMean μ g b) :
    TwinMean μ (fun t a => f t a - g t a) (c-b) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

lemma swap [SFinite μ] (h : TwinMean μ f c) :
    TwinMean μ (fun t a => f t a.swap) c :=
  let mp : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := ⟨by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; fun_prop), Measure.prod_swap⟩
  ⟨fun t => mp.integrable_comp_of_integrable (h.int t),
    h.mean.congr (fun t => int_map mp (f t) (h.int t).aestronglyMeasurable)⟩

variable {ι : Type*} {s : Finset ι} {F : ι → ℝ → Ω × Ω → ℝ} {C : ι → ℝ}

lemma sum (h : ∀ i ∈ s, TwinMean μ (F i) (C i)) :
    TwinMean μ (fun t a => ∑ i ∈ s, F i t a) (∑ i ∈ s, C i) :=
  ⟨fun t => integrable_finsetSum _ (fun i hi => (h i hi).int t),
    (ShiftMean.sum (fun i hi => (h i hi).mean)).congr
      (fun t => integral_finsetSum _ (fun i hi => (h i hi).int t))⟩

lemma random [IsProbabilityMeasure μ] {α : Type*} [Fintype α]
    (u v : ι → α) (hne : ∀ i ∈ s, u i ≠ v i)
    (h : ∀ i ∈ s, TwinMean μ (F i) (C i))
    (hb : ∀ t (a : α → Ω), ∑ i ∈ s, F i t (a (u i), a (v i)) ≤ b) :
    ∑ i ∈ s, C i ≤ b :=
  (ShiftMean.sum (fun i hi => (h i hi).mean)).le
    (fun t => random_pairs (fun _ => μ) s u v hne (fun i => F i t)
      (fun i hi => (h i hi).int t) (hb t))

end TwinMean

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Rail.Average




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


private lemma quarter_avg {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ]
    {f : α → α} (h : MeasurePreserving f μ ν)
    {F : α → ℝ} (hm : Measurable F) {c B : ℝ} (hb : ∀ x, |F x| ≤ B)
    (hc : ∀ x, F x + F (f x) = 2*c) :
    ((∫ x, F x ∂μ) + ∫ x, F x ∂ν) / 2 = μ.real Set.univ * c := by
  rw [← int_map h F hm.aestronglyMeasurable, ← integral_add
    (intable_c hm.aestronglyMeasurable _ hb)
    (intable_c (hm.fun_comp h.measurable).aestronglyMeasurable _ (fun _ => hb _))]
  simp_rw [hc, integral_const, smul_eq_mul]
  ring

open Set

lemma Rail.avg {p : Nat.Primes} {d θ : ℝ} (R : Rail d θ)
    (ht : TraceAngle p θ) {F : ℝ × ℝ → ℝ} (hm : Measurable F)
    {B c : ℝ} (hb : ∀ v, |F v| ≤ B)
    (hc : ∀ u v, F (u,v) + F (v,-u) = 2*c)
    {φ : ℝ} (hφ : φ = θ ∨ φ = 2*θ) (a b : ℝ) :
    ShiftMean
      (fun t => ∫ z, F (pairAt φ z.2) ∂R.strip (Ioc (t+a) (t+b)))
      (max (b-a) 0 * ∫ v, F v ∂pair φ) := by
  rw [← int_map (pair_mp φ) F hm.aestronglyMeasurable]
  have vol (t : ℝ) : (volume.restrict (Ioc (t+a) (t+b))).real univ = max (b-a) 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
      volume_real_Ioc, add_sub_add_left_eq_sub]
  by_cases h : θ ≠ π/2
  · apply ShiftMean.of_eq
    intro t
    rw [R.strip_gaussian (ht.irrational h) measurableSet_Ioc measure_Ioc_lt_top.ne,
      integral_fun_snd (fun v => F (pairAt φ v)), vol, smul_eq_mul]
  push Not at h
  subst θ
  rcases hφ with rfl|rfl
  · have eq (v) : pairAt (π/2) v = v := by simp [pairAt]
    simp_rw [eq]
    have mp : MeasurePreserving (fun v => (v.2,-v.1)) (gauss.prod gauss) (gauss.prod gauss) := by
      have swap : MeasurePreserving Prod.swap (gauss.prod gauss) (gauss.prod gauss) :=
        ⟨by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; fun_prop), Measure.prod_swap⟩
      exact ((MeasurePreserving.id gauss).prod gauss_neg).comp swap
    have val := quarter_avg mp hm hb (c := c) (fun v => hc v.1 v.2)
    rw [add_self_div_two, probReal_univ, one_mul] at val
    rw [val]
    apply ShiftMean.of_step d
    intro t
    have mps := R.strip_step_Ioc 1 (t+a) (t+b)
    simp only [Nat.cast_one, one_mul, add_right_comm t _ d] at mps
    rw [quarter_avg mps (hm.fun_comp measurable_snd) (c := c)
        (fun z => hb z.2) (fun z => by simpa [railShift, rot] using hc z.2.1 z.2.2)]
    rw [measureReal_def, R.strip_univ measurableSet_Ioc, ← measureReal_def, volume_real_Ioc, add_sub_add_left_eq_sub]
  · have eq (v) : pairAt (2*(π/2)) v = (v.1,-v.1) := by
      rw [show 2*(π/2) = π by ring]
      simp [pairAt]
    simp_rw [eq]
    apply ShiftMean.of_eq
    intro t
    have hh := int_map (R.strip_marginal (s := Ioc (t+a) (t+b)) measurableSet_Ioc)
      (fun v => F (v.2,-v.2)) (by exact (hm.fun_comp (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; fun_prop))).aestronglyMeasurable)
    rw [integral_fun_snd (fun x => F (x,-x)), vol, smul_eq_mul] at hh
    rw [integral_fun_fst (fun x => F (x,-x)), probReal_univ, one_smul]
    exact hh

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Cell.Reward




namespace Conjectures.Bsd.SeedTests.Window

open Filter MeasureTheory Real
open scoped Topology


lemma cov_colored (θ : Nat.Primes → ℝ) (χ : Color) (q : PPIdx) (a b : ℝ) :
    clipCov (ppAngle (colored θ χ) q) a b = hue χ q * clipCov (ppAngle θ q) a b := by
  have eq (φ : ℝ) : clipCov φ a b =
      ∫ v, clip a v.1 * clip b (cos φ * v.1 + sin φ * v.2) ∂gauss.prod gauss :=
    (int_map (pair_mp φ) (fun v => clip a v.1 * clip b v.2) (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; fun_prop))).symm
  rw [eq, eq, ← integral_const_mul]
  congr 1
  ext v
  unfold hue ppAngle colored
  split
  · unfold ppow
    split
    · push_cast
      rw [mul_add, cos_add_two_pi, sin_add_two_pi]
      ring
    · simp [-neg_add_rev, ← neg_add, clip_neg]
  · simp

namespace Palette

variable (P : Palette) (X : ℝ)

lemma covAvg_colored (θ : Nat.Primes → ℝ) (χ : Color) (q : PPIdx) (t : ℝ) :
    P.covAvg (ppAngle (colored θ χ) q) t =
      hue χ q * P.covAvg (ppAngle θ q) t := by
  unfold covAvg
  rw [← integral_const_mul]
  simp_rw [cov_colored, mul_left_comm (hue χ q) (P.ff _)]

lemma meas_payoff (h : ℝ) :
    Measurable (fun x : Two × ℝ × ℝ => P.payoff X h x.1 x.2.1 x.2.2) := by
  unfold payoff; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; fun_prop)

lemma payoff_bdd (h : ℝ) : ∃ B, ∀ a u v, |P.payoff X h a u v| ≤ B := by
  have hb := bank_nonneg X
  have hc := P.cap_pos
  have hj := jitter_pos X
  have hw := jitWeight_nonneg X
  let b₀ := bank X * 2
  let c₀ := 2*P.cap
  let d₀ := c₀ / jitter X
  refine ⟨(2*2)*(b₀*b₀ + |h| *(c₀*c₀) + jitWeight X*(d₀*d₀)), fun a u v => ?_⟩
  have hc' (s w) : |clip (P.C s) w| ≤ c₀ :=
    (clip_le_left ..).trans (by rw [abs_of_pos (P.C_pos _)]; exact P.C_le _)
  have hd' (s w) : |clip (P.C s / jitter X) w| ≤ d₀ :=
    (clip_le_left ..).trans (by
      rw [abs_of_pos (div_pos (P.C_pos _) hj)]
      exact div_le_div_of_nonneg_right (P.C_le _) hj.le)
  rw [payoff, abs_mul, abs_of_pos (P.ff_pos _)]
  apply mul_le_mul (P.ff_le _) _ (abs_nonneg _) (by norm_num)
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, abs_mul]
    gcongr
    · exact P.abs_b ..
    · exact P.abs_b ..
    · exact hc' ..
    · exact hc' ..
  · rw [abs_mul, abs_mul, abs_of_nonneg hw]
    gcongr <;> exact hd' ..

lemma int_bankProd :
    ∫ a, P.fb X a.1 * P.fb X a.2 ∂P.two = P.zCoeff X := by
  rw [integral_prod_mul, zCoeff, bankAvg, sq]

def payMean (h : ℝ) (v : ℝ × ℝ) :=
  ∫ a, P.payoff X h a v.1 v.2 ∂P.two

lemma pay_quarter (h u v : ℝ) :
    P.payMean X h (u,v) + P.payMean X h (v,-u) = 2 * P.zCoeff X := by
  obtain ⟨B,hB⟩ := P.payoff_bdd X h
  have hi u v : Integrable (fun a => P.payoff X h a u v) P.two :=
    intable_c (Measurable.aestronglyMeasurable (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop))) B (fun _ => hB ..)
  have hi' : Integrable (fun a => P.payoff X h a.swap v (-u)) P.two :=
    P.swap.integrable_comp_of_integrable (hi _ _)
  unfold payMean
  dsimp only
  rw [← int_map P.swap _ (hi v (-u)).aestronglyMeasurable,
    ← integral_add (hi _ _) hi', ← int_bankProd, ← integral_const_mul]
  congr 1
  ext a
  simp only [payoff, ff, Prod.fst_swap, Prod.snd_swap, clip_neg, fb]
  ring

lemma measurable_payMean (h : ℝ) : Measurable (P.payMean X h) := by
  unfold payMean
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)

lemma int_pay (h φ : ℝ) :
    ∫ v, P.payMean X h v ∂pair φ =
      P.zCoeff X + h * P.covAvg φ 1 + jitWeight X * P.covAvg φ (jitter X) := by
  let F (t : ℝ) (a : Two) := P.ff a * clipCov φ (P.C a.1 / t) (P.C a.2 / t)
  have eq (a : Two) :
      ∫ v, P.payoff X h a v.1 v.2 ∂pair φ =
        P.fb X a.1 * P.fb X a.2 + h * F 1 a + jitWeight X * F (jitter X) a := by
    unfold payoff F clipCov
    rw [integral_const_mul, integral_add _ ((clip_prod_int _ _).const_mul _),
      integral_add (integrable_const _) ((clip_prod_int _ _).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      div_one, div_one]
    · unfold fb ff; ring
    · exact (integrable_const _).add ((clip_prod_int _ _).const_mul _)
  have i₁ : Integrable (fun a => P.fb X a.1 * P.fb X a.2) P.two :=
    (P.fb_int _).mul_prod (P.fb_int _)
  have i₂ (t) : Integrable (F t) P.two := P.intable_cov ..
  unfold payMean
  rw [integral_integral_swap]
  · simp_rw [eq]
    rw [integral_add _ ((i₂ _).const_mul _), integral_add i₁ ((i₂ 1).const_mul _),
      int_bankProd, integral_const_mul, integral_const_mul]
    · rfl
    · exact i₁.add ((i₂ _).const_mul _)
  · obtain ⟨B,hB⟩ := P.payoff_bdd X h
    exact intable_c (Measurable.aestronglyMeasurable
      (by unfold Function.uncurry; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop))) B (fun _ => hB ..)

variable {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}

lemma mean_reward (R : Tracks S θ) (χ : Color) (q : PPIdx) (hq : q.1 ∈ S)
    (ht : TraceAngle q.1 (θ q.1)) (x y i : ℝ) :
    TwinMean P.law (P.reward X R χ q x y i)
      (tent (y-x-shift q) * (P.zCoeff X + i * P.covAvg (ppAngle (colored θ χ) q) 1 +
        jitWeight X * P.covAvg (ppAngle θ q) (jitter X))) := by
  let φ := ppAngle θ q
  let h := i * hue χ q
  obtain ⟨B,hB⟩ := P.payoff_bdd X h
  let lo := max x (y-shift q)
  let hi := min x (y-shift q) + width
  let μ (t : ℝ) := (R.rail q.1 hq).strip (Set.Ioc (t+lo) (t+hi))
  have (t : ℝ) : IsFiniteMeasure (μ t) := by unfold μ; infer_instance
  let F (t : ℝ) (a : Two) (z : RailPoint) :=
    P.payoff X h
      (P.atStyle (z.1 - (t+x)) a.1, P.atStyle (z.1 + shift q - (t+y)) a.2)
      z.2.1 (rot φ z.2).1
  have hF (t) : Integrable (Function.uncurry (F t)) (P.two.prod (μ t)) :=
    intable_c (Measurable.aestronglyMeasurable
      (by unfold Function.uncurry F; (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop))) B (fun _ => hB ..)
  rw [show P.reward X R χ q x y i =
      (fun t a => ∫ z, F t a z ∂μ t) by
    funext t a
    rw [reward, Tracks.strip, dite_eq_left hq, stripe, add_assoc t (min _ _) width]]
  refine ⟨fun t => (hF t).integral_prod_left, ?_⟩
  have hφ : φ = θ q.1 ∨ φ = 2 * θ q.1 := by
    unfold φ ppAngle ppow; split <;> simp
  rw [covAvg_colored, ← mul_assoc, ← int_pay,
    show tent (y-x-shift q) = max (hi-lo) 0 by
      unfold hi lo tent; congr 1; grind]
  apply ((R.rail q.1 hq).avg ht (P.measurable_payMean X h)
    (fun _ => abs_int_le (fun _ => hB ..))
    (P.pay_quarter X h) hφ lo hi).congr
  intro t
  rw [integral_integral_swap (hF t)]
  apply integral_congr_ae
  exact .of_forall fun z => int_map
    ((P.at_mp (z.1 - (t+x))).prod (P.at_mp (z.1 + shift q - (t+y))))
    (fun a => P.payoff X h a z.2.1 (rot φ z.2).1)
    (Measurable.aestronglyMeasurable (by (have := @Palette.meas_fp; have := @Palette.measurable_wrap; have := @Palette.meas_atStyle; have := @Palette.meas_z; have := @Palette.meas_C; have := @Palette.meas_f; have := @continuous_rot; have := @measurable_rot; have := @continuous_railShift; have := @measurable_railShift; have := @continuous_clip; have := @measurable_clip; have := @continuous_phase; have := @measurable_phase; have := @measurable_pairAt; have := @continuous_clipCov; have := @measurable_clipCov; have := @continuous_mixed; have := @measurable_mixed; have := @Palette.meas_b; have := @Palette.meas_fb; have := @Palette.meas_ff; have := @Palette.meas_payoff; fun_prop)))

end Palette

end Conjectures.Bsd.SeedTests.Window
-- ===== OAI.NumberTheory.RankCircuits.Window.Thin.Behrend




namespace Conjectures.Bsd.SeedTests.Window

open Filter Real
open scoped Topology
namespace Thin


/-- No nontrivial small-coefficient average. -/
def Avoid {p : ℕ} (s : Finset (ZMod p)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
    (a : ZMod p) * x + b * y = (a+b) * z → x = y

private lemma map_lt {n d : ℕ} {x : Fin n → ℕ} (hx : ∀ i, x i < d) :
    Behrend.map d x < d ^ n := by
  induction n with
  | zero => rw [Behrend.map_zero, pow_zero]; exact Nat.zero_lt_one
  | succ n ih =>
    rw [Behrend.map_succ', pow_succ]
    calc
      _ < d + Behrend.map d (x ∘ Fin.succ) * d := by gcongr; exact hx 0
      _ = (Behrend.map d (x ∘ Fin.succ) + 1) * d := by ring
      _ ≤ _ := Nat.mul_le_mul_right d (ih (fun i => hx i.succ))

private lemma sphere_rigid {n d k a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {x y z : Fin n → ℕ}
    (hx : x ∈ Behrend.sphere n d k) (hy : y ∈ Behrend.sphere n d k)
    (hz : z ∈ Behrend.sphere n d k)
    (he : a • x + b • y = (a+b) • z) :
    x = y := by
  have hs {v} (hv : v ∈ Behrend.sphere n d k) : ∑ i, (v i:ℝ)^2 = k := by
    exact_mod_cast (Finset.mem_filter.mp hv).2
  have hid (i) : (a:ℝ)*b * ((x i:ℝ) - y i)^2 =
      ((a:ℝ)+b)*a * (x i:ℝ)^2 + ((a:ℝ)+b)*b * (y i:ℝ)^2 -
        ((a:ℝ)+b)^2 * (z i:ℝ)^2 := by
    have hh : (a:ℝ) * x i + b * (y i:ℝ) = ((a:ℝ)+b) * z i := by
      exact_mod_cast congrFun he i
    linear_combination -congrArg (fun t : ℝ => t^2) hh
  have hsum : ∑ i, (a:ℝ)*b * ((x i:ℝ) - y i)^2 = 0 := by
    simp_rw [hid]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, hs hx, hs hy, hs hz]
    ring
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hsum
    i (Finset.mem_univ _)
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hi).resolve_left (by positivity)))

private lemma behrend_aux (n d p : ℕ) (hp : (8*d)^n ≤ p) :
    ∃ s : Finset (ZMod p), Avoid s ∧ (d:ℝ)^n / (n * (d:ℝ)^2) ≤ s.card := by
  obtain ⟨k, hk⟩ := Behrend.exists_large_sphere n d
  let T := Behrend.sphere n d k
  let f (x : Fin n → ℕ) : ZMod p := Behrend.map (8*d) x
  have hd {x} (hx : x ∈ T) := Behrend.mem_box.mp (Behrend.sphere_subset_box hx)
  have hf : Set.InjOn f {x | ∀ i, x i < 8*d} := by
    intro x hx y hy h
    have hv := congrArg ZMod.val h
    simp only [f,
      ZMod.val_natCast_of_lt ((map_lt hx).trans_le hp),
      ZMod.val_natCast_of_lt ((map_lt hy).trans_le hp)] at hv
    exact Behrend.map_injOn hx hy hv
  refine ⟨T.image f, ?_, ?_⟩
  · intro x hx' y hy' z hz' a b ha hb hab he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    apply congrArg f
    apply sphere_rigid ha hb hx hy hz
    apply hf
    · intro i
      change a * x i + b * y i < _
      calc
        _ < a*d + b*d := add_lt_add
          (Nat.mul_lt_mul_of_pos_left (hd hx i) ha) (Nat.mul_lt_mul_of_pos_left (hd hy i) hb)
        _ ≤ _ := by rw [← add_mul]; gcongr
    · intro i
      exact (Nat.mul_lt_mul_of_pos_left (hd hz i) (Nat.add_pos_left ha b)).trans_le
        (Nat.mul_le_mul_right d hab)
    · simp only [f, map_add, map_nsmul, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
      exact he
  · have hf' : Set.InjOn f (T : Set _) := by
      apply hf.mono
      intro x hx i
      exact (hd hx i).trans_le (by omega)
    rw [Finset.card_image_of_injOn hf']
    push_cast at hk
    exact hk

/-- At any polynomial scale we have a prime cyclic group and a weighted-AP-free
set of density high enough that even `K` pair-extraction losses cost at most `X`. -/
lemma behrend (A K : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∃ (p : ℕ) (s : Finset (ZMod p)) (L : ℝ),
      p.Prime ∧ X^A < p ∧ Avoid s ∧ 0 ≤ L ∧ L^K ≤ X ∧
      (p:ℝ)^2 ≤ s.offDiag.card * L := by
  let r := 5*K+1
  let n := r * (A+3)
  have hr : 1 ≤ r := Nat.succ_pos _
  have hn : 3 ≤ n := by unfold n; nlinarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht : Tendsto (fun X : ℝ => X ^ (r:ℝ)⁻¹) atTop atTop :=
    tendsto_rpow_atTop (by positivity)
  let C : ℝ := 2 * 8^n * n
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (2 * (n:ℝ))),
    ht.eventually (eventually_ge_atTop (32 * C^2))] with X hX hy hy'
  let y := X ^ (r:ℝ)⁻¹
  change _ ≤ y at hy
  change _ ≤ y at hy'
  have hyr : y^r = X := rpow_inv_natCast_pow (by linarith) (by omega)
  have hy1 : 1 ≤ y := one_le_rpow hX (by positivity)
  let d := ⌈y⌉₊
  have hd : y ≤ d := Nat.le_ceil _
  have hy0 : 0 < y := by linarith
  have hd' : (d:ℝ) ≤ 2*y := (Nat.ceil_lt_add_one hy0.le).le.trans (by linarith)
  have hd0 : (0:ℝ) < d := hy0.trans_le hd
  have : 0 < d := by exact_mod_cast hd0
  obtain ⟨p,hp,hp₁,hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul ((8*d)^n) (by positivity)
  obtain ⟨s,hs,hcard⟩ := behrend_aux n d p hp₁.le
  refine ⟨p,s,y^5,hp,?_,hs,by positivity,?_,?_⟩
  · calc
      X^A ≤ X^(A+3) := by gcongr; omega
      _ = y^n := by rw [← hyr, ← pow_mul]
      _ ≤ (8 * (d:ℝ))^n := by gcongr; linarith
      _ < _ := by exact_mod_cast hp₁
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ hy1 (Nat.le_succ _)).trans_eq hyr
  have hs2 : (2:ℝ) ≤ s.card := by
    apply le_trans _ hcard
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 2 * n * (d:ℝ)^2 := by ring
      _ ≤ (d:ℝ) * d^2 := by gcongr; exact hy.trans hd
      _ = (d:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (hy1.trans hd) hn
  have hoff : (s.card:ℝ)^2 ≤ s.offDiag.card * 2 := by
    have : 2 ≤ s.card := by exact_mod_cast hs2
    rw [Finset.offDiag_card, Nat.cast_sub (by nlinarith), Nat.cast_mul]
    nlinarith only [hs2]
  have hp' : (p:ℝ) ≤ s.card * C * (2*y)^2 := calc
    _ ≤ 2 * (8 * (d:ℝ))^n := by exact_mod_cast hp₂
    _ = 2 * 8^n * (d:ℝ)^n := by rw [mul_pow]; ring
    _ ≤ 2 * 8^n * (s.card * (n * (d:ℝ)^2)) := by
      gcongr 1
      exact (div_le_iff₀ (by positivity)).mp hcard
    _ = s.card * C * (d:ℝ)^2 := by unfold C; ring
    _ ≤ _ := by unfold C; gcongr
  calc
    _ ≤ (s.card * C * (2*y)^2)^2 := by gcongr
    _ = (s.card:ℝ)^2 * (16*C^2) * y^4 := by ring
    _ ≤ s.offDiag.card * 2 * (16*C^2) * y^4 := by gcongr 2
    _ = s.offDiag.card * (32*C^2) * y^4 := by ring
    _ ≤ s.offDiag.card * y * y^4 := by gcongr 2
    _ = _ := by ring

end Thin

end Conjectures.Bsd.SeedTests.Window
