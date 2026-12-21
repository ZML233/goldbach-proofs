import Conjectures.Goldbach.RoughProfileMajorApproximation.Cumulative
import Conjectures.Goldbach.RoughProfileMajorApproximation.Weights
import Conjectures.Goldbach.RoughOneSidedShapeLimit

/-! # Disintegration over the exact moving total -/

section RPShearPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM


def row {k : ℕ} (t : ℝ) (y : Fin k → ℝ) := put (Fin.last k) y (t - ∑ j, y j)

lemma row_cast {k : ℕ} (t : ℝ) (y : Fin k → ℝ) (j : Fin k) :
    row t y j.castSucc = y j := by
  simpa only [row,put,Fin.succAbove_last_apply] using
    ((Fin.last k).insertNth_apply_succAbove (α := fun _ => ℝ) (t - ∑ j, y j) y j)

lemma row_last {k : ℕ} (t : ℝ) (y : Fin k → ℝ) :
    row t y (Fin.last k) = t - ∑ j, y j := by
  exact (Fin.last k).insertNth_apply_same (α := fun _ => ℝ) _ _

lemma row_sum {k : ℕ} (t : ℝ) (y : Fin k → ℝ) : ∑ j, row t y j = t := by
  rw [Fin.sum_univ_castSucc]
  simp_rw [row_cast,row_last]
  abel

lemma row_scale {k : ℕ} (t : ℝ) (y : Fin k → ℝ) :
    row t (t • y) = fun j => t * lift k y j := by
  funext j
  refine Fin.lastCases (motive := fun r => row t (t • y) r = t * lift k y r) ?_ (fun i => ?_) j
  · rw [row_last]
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,lift,Fin.val_last,lt_self_iff_false,
      dite_false]
    ring
  · rw [row_cast]
    simp [lift]

lemma shear_integral {k : ℕ} (f : (Fin (k+1) → ℝ) → ℝ) (hf : Integrable f) :
    (∫ u, f u) = ∫ t : ℝ, ∫ y, f (row t y) := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)).symm
  let g : ℝ × (Fin k → ℝ) → ℝ := fun p => f (put (Fin.last k) p.2 p.1)
  have hg : Integrable g (volume.prod volume) := hp.integrable_comp_of_integrable hf
  have hs : MeasurePreserving
      (fun p : (Fin k → ℝ) × ℝ => (p.1, p.2 - ∑ i, p.1 i))
      (volume.prod volume) (volume.prod volume) := by
    refine (MeasurePreserving.id volume).skew_product
      (g := fun (y : Fin k → ℝ) (t : ℝ) => t - ∑ i, y i) (by unfold Function.uncurry;fun_prop) ?_
    filter_upwards with y
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_right volume _).map_eq
  have hg' : Integrable (fun p : (Fin k → ℝ) × ℝ => g p.swap) (volume.prod volume) := hg.swap
  have hu : Integrable (Function.uncurry (fun (y : Fin k → ℝ) (t : ℝ) => f (row t y)))
      (volume.prod volume) := hs.integrable_comp_of_integrable hg'
  rw [← hp.integral_comp' f]
  change (∫ p, g p ∂volume.prod volume) = _
  rw [integral_prod_symm _ hg, ← integral_integral_swap hu]
  apply integral_congr_ae
  filter_upwards with y
  exact (integral_sub_right_eq_self (fun x => f (put (Fin.last k) y x)) (∑ j, y j)).symm

lemma kernel_row {k : ℕ} {A B t : ℝ} (i : ℕ) (ht : t ∈ Set.Ioc A B) (hp : 0 < t)
    (y : Fin k → ℝ) : kernel i A B (row t (t • y)) =
    Real.exp t / t^(k+1) * density k i y := by
  unfold kernel
  simp only [row_sum,ite_eq_left (show A < t ∧ t ≤ B from ht)]
  rw [row_scale]
  have hh (j : Fin (k+1)) : t * lift k y j / t = lift k y j := by field_simp
  simp_rw [hh]
  rw [Finset.prod_mul_distrib, Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold density
  simp only [div_eq_mul_inv,mul_inv]
  ring

lemma kernel_section {k : ℕ} {A B : ℝ} (i : ℕ) (hA : 0 ≤ A) (t : ℝ) :
    (∫ y : Fin k → ℝ, kernel i A B (row t y)) =
    (Set.Ioc A B).indicator (fun t => Real.exp t / t * mass k i) t := by
  by_cases ht : t ∈ Set.Ioc A B
  · have hp := hA.trans_lt ht.1
    rw [Set.indicator_of_mem ht]
    have e := Measure.integral_comp_smul_of_nonneg volume
      (fun y : Fin k → ℝ => kernel i A B (row t y)) t (hR:=hp.le)
    simp only [Module.finrank_pi,Fintype.card_fin,smul_eq_mul,kernel_row i ht hp] at e
    rw [integral_const_mul] at e
    rw [← mul_right_inj' (inv_ne_zero (pow_ne_zero k hp.ne')),← e, mass,pow_succ]
    field_simp
  · rw [Set.indicator_of_notMem ht]
    have he (y : Fin k → ℝ) : kernel i A B (row t y) = 0 := by
      unfold kernel; simp only [row_sum,ite_eq_right (show ¬(A < t ∧ t ≤ B) from ht)]
    simp [he]

lemma continuum {k : ℕ} {A B : ℝ} {i : ℕ} (hA : 0 ≤ A)
    (hf : Integrable (kernel (k:=k) i A B)) :
    (∫ u : Fin (k+1) → ℝ, kernel i A B u) =
      (∫ t in Set.Ioc A B, Real.exp t / t) * mass k i := by
  rw [shear_integral _ hf]
  simp_rw [kernel_section i hA (k:=k)]
  rw [integral_indicator measurableSet_Ioc,integral_mul_const]

end RPM
end

end RPShearPart

section RPSupportPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM

open Real
open scoped ENNReal

def mid (X : ℕ) := log (X:ℝ)/2

def rect (k X : ℕ) := Set.univ.pi (fun _ : Fin (k+1) => Set.Ioc (bot X) (top X))

lemma in_box {k X : ℕ} {u : Fin (k+1) → ℝ} (hu : u ∈ rect k X) :
    Box (bot X) (top X) u := fun j => Set.Ioc_subset_Icc_self (hu j (Set.mem_univ _))

lemma kernel_zero {k X : ℕ} {i : ℕ} {B : ℝ} (hl : 1 ≤ bot X) (hh : B ≤ top X)
    (u : Fin (k+1) → ℝ) (hu : u ∉ rect k X) : kernel i (mid X) B u = 0 := by
  unfold kernel
  dsimp only
  split
  next hs =>
    have h : 0 < ∑ i, u i := by unfold bot at hl;unfold mid at hs;linarith [hs.1]
    unfold shape
    split
    next hx =>
      exfalso
      apply hu
      have hu' (j) : bot X < u j := by
        have hz := (le_div_iff₀ h).mp (hx j)
        unfold a₀ at hz
        unfold bot at *
        unfold mid at hs
        linarith [hs.1]
      intro j _
      exact ⟨hu' j, (Finset.single_le_sum (f:=u) (fun l _ => by linarith [hu' l])
        (Finset.mem_univ j)).trans (hs.2.trans hh)⟩
    next => simp
  next => rfl

lemma rect_pi (k X : ℕ) :
    (volume : Measure (Fin (k+1) → ℝ)).restrict (rect k X) =
      Measure.pi (fun _ : Fin (k+1) => volume.restrict (Set.Ioc (bot X) (top X))) :=
  Measure.restrict_pi_pi (fun _ => volume) _

lemma cont_pi (k X q : ℕ) :
    Measure.pi (fun _ : Fin (k+1) => cont X q) =
      ENNReal.ofReal (q.totient:ℝ)⁻¹ ^ (k+1) •
        (volume : Measure (Fin (k+1) → ℝ)).restrict (rect k X) := by
  apply Measure.pi_eq
  intro s _
  rw [rect_pi,smul_apply,smul_eq_mul,Measure.pi_pi]
  simp only [cont,smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

lemma kernel_int {k X i : ℕ} {B C : ℝ} (hl : 1 ≤ bot X) (hh : B ≤ top X)
    (hf : Measurable (kernel (k:=k) i (mid X) B))
    (hb : ∀ u : Fin (k+1) → ℝ, Box (bot X) (top X) u → |kernel i (mid X) B u| ≤ C) :
    Integrable (kernel (k:=k) i (mid X) B) := by
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s:=rect k X) _ (kernel_zero hl hh)
  rw [IntegrableOn,rect_pi]
  exact box_int _ (fun _ => (ae_restrict_mem measurableSet_Ioc).mono
    (fun _ hy => Set.Ioc_subset_Icc_self hy)) hf hb

lemma kernel_cont {k X i : ℕ} {B C : ℝ} (q : ℕ) (hl : 1 ≤ bot X) (hh : B ≤ top X)
    (hf : Measurable (kernel (k:=k) i (mid X) B))
    (hb : ∀ u : Fin (k+1) → ℝ, Box (bot X) (top X) u → |kernel i (mid X) B u| ≤ C) :
    (∫ u, kernel i (mid X) B u ∂Measure.pi (fun _ : Fin (k+1) => cont X q)) =
      ((q.totient:ℝ)⁻¹)^(k+1) * ((∫ t in Set.Ioc (mid X) B, exp t / t) * mass k i) := by
  have hp : 0 ≤ mid X := by unfold mid; exact div_nonneg (log_natCast_nonneg _) (by norm_num)
  rw [cont_pi, integral_smul_measure, smul_eq_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity),
    setIntegral_eq_integral_of_forall_compl_eq_zero (kernel_zero hl hh),
    continuum hp (kernel_int hl hh hf hb)]

end RPM
end

end RPSupportPart

section RPTuplesPart

noncomputable section
open MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace RPM


def part {k : ℕ} (i X : ℕ) (B : ℝ) (p : Fin (k+1) → ℕ) :=
  let s := Real.log (∏ j, p j : ℕ)
  if mid X < s ∧ s ≤ B then shape i (PrimeShape.shape k p) / (k+1).factorial else 0

def Tu (k i X : ℕ) (B : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ p ∈ (PrimeShape.T k a₀ (2*X)).filter (fun p => P (∏ j, p j)), part i X B p

def Nt (i X : ℕ) (B : ℝ) (P : ℕ → Prop) : ℝ :=
  ∑ n ∈ (atoms X).filter (fun n : ℕ => Real.log (n:ℝ) ≤ B ∧ P n), f i n

end RPM
end

end RPTuplesPart
