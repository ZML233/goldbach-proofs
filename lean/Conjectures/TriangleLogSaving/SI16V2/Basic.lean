import Conjectures.TriangleLogSaving.SI16V2.Gram
import Conjectures.TriangleLogSaving.SI16V2.Scan

/- Throughout, the reflection is tested on dilates of one fixed window.
The test interval may be a proper subinterval of the original scan. -/
namespace Sixteen
open Finset MeasureTheory Real
open scoped ComplexConjugate
noncomputable section

structure Window (w : ℝ → ℝ) : Prop where
  smooth : ∀ n : ℕ, ContDiff ℝ n w
  mid : w (1/2) = 1
  pos : ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < w x
  out : ∀ x : ℝ, x ∉ Set.Ioo (0:ℝ) 1 → w x = 0
  inc : MonotoneOn w (Set.Icc 0 (1/2))
  dec : AntitoneOn w (Set.Icc (1/2) 1)

structure UnitCM (a : ℕ → ℂ) : Prop where
  unit : ∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1
  mul : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m * a n

def W (w : ℝ → ℝ) (u H y : ℝ) := w ((y-u)/H)
def mass (w : ℝ → ℝ) := ∫ x, w x
def Y (B : ℝ → ℝ) (y : ℝ) := exp (-deriv B y)
def speed (B : ℝ → ℝ) (y : ℝ) := 2*π*deriv (Y B) y
def J (u H : ℝ) := Set.Icc u (u+H)
def F (K : ℕ) (a : ℕ → ℂ) (y : ℝ) :=
  ∑ n ∈ Icc 1 K, a n * E (-(log n)*y) / (√n:ℂ)
def defect (B : ℝ → ℝ) (K : ℕ) (a : ℕ → ℂ) (y : ℝ) :=
  F K a y - E (B y)*star (F K a y)
def energy (v : ℝ → ℝ) (f : ℝ → ℂ) := ∫ y, v y * ‖f y‖^2

structure Slice (D : ℕ → ℝ) (X u H : ℝ) (B : ℝ → ℝ) : Prop where
  xp : 0 < X
  hp : 0 < H
  smooth : ∀ n : ℕ, ContDiff ℝ n B
  bounds : ∀ y ∈ J u H, 5/7 ≤ speed B y ∧ speed B y ≤ 5/3
  jets : ∀ j : ℕ, 2 ≤ j → ∀ y ∈ J u H, |iteratedDeriv j B y| ≤ D j*X^((1:ℤ)-(j:ℤ))
  lo : X ≤ Y B u
  hi : Y B (u+H) ≤ 2*X

variable {a : ℕ → ℂ} {w B : ℝ → ℝ} {u H X : ℝ} {D : ℕ → ℝ}

lemma UnitCM.one (ha : UnitCM a) : a 1 = 1 := by
  have hn : a 1 ≠ 0 := norm_ne_zero_iff.mp (by rw [ha.unit 1 le_rfl]; norm_num)
  apply mul_left_cancel₀ hn
  simpa only [one_mul,mul_one] using (ha.mul 1 1 le_rfl le_rfl).symm

lemma Window.bd (hw : Window w) (x : ℝ) : 0 ≤ w x ∧ w x ≤ 1 := by
  by_cases h : x ∈ Set.Ioo (0:ℝ) 1
  · refine ⟨(hw.pos x h).le,?_⟩
    rcases le_total x (1/2) with hl|hl
    · exact (hw.inc ⟨h.1.le,hl⟩ ⟨by norm_num,le_rfl⟩ hl).trans_eq hw.mid
    · exact (hw.dec ⟨le_rfl,by norm_num⟩ ⟨hl,h.2.le⟩ hl).trans_eq hw.mid
  rw [hw.out _ h]
  norm_num

lemma Window.inner (hw : Window w) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/2) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : ℝ, r ≤ x → x ≤ 1-r → m ≤ w x := by
  refine ⟨min (w r) (w (1-r)),lt_min (hw.pos _ ⟨hr,by linarith⟩)
    (hw.pos _ ⟨by linarith,by linarith⟩),?_⟩
  intro x hx hx'
  rcases le_total x (1/2) with h|h
  · exact (min_le_left _ _).trans (hw.inc ⟨hr.le,hr'⟩ ⟨hr.le.trans hx,h⟩ hx)
  · exact (min_le_right _ _).trans
      (hw.dec ⟨h,by linarith⟩ ⟨by linarith,by linarith⟩ hx')

lemma Window.mp (hw : Window w) : 0 < mass w :=
  (SixteenModel.w_integral_pos hw.smooth hw.pos hw.out).1

lemma Window.cont (hw : Window w) (u H : ℝ) : Continuous (W w u H) :=
  (hw.smooth 0).continuous.comp (by fun_prop : Continuous (fun y => (y-u)/H))

lemma Window.nn (hw : Window w) (u H y : ℝ) : 0 ≤ W w u H y := (hw.bd _).1

lemma Window.zero (hw : Window w) (hH : 0 < H) {y : ℝ} (hy : y ∉ J u H) :
    W w u H y = 0 := by
  apply hw.out
  intro h
  have h1 := (lt_div_iff₀ hH).mp h.1
  have h2 := (div_lt_iff₀ hH).mp h.2
  exact hy ⟨by linarith,by linarith⟩

lemma Window.compact (hw : Window w) (u : ℝ) (hH : 0 < H) : HasCompactSupport (W w u H) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := u) (b := u+H)) ?_
  exact fun _ h => by_contra fun hn => h (hw.zero hH hn)

lemma Window.int (hw : Window w) (u : ℝ) (hH : 0 < H) : Integrable (W w u H) :=
  (hw.cont _ _).integrable_of_hasCompactSupport (hw.compact u hH)

lemma scaled (w : ℝ → ℝ) (u : ℝ) (hH : 0 < H) : mass (W w u H) = H * mass w :=
  SixteenModel.scaled_w_integral hH

lemma Window.restrict (hw : Window w) (u : ℝ) (hH : 0 < H) (f : ℝ → ℝ) :
    (∫ y in J u H, W w u H y * f y) = ∫ y, W w u H y * f y := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [hw.zero hH hx,zero_mul]

lemma Window.mass_restrict (hw : Window w) (u : ℝ) (hH : 0 < H) :
    (∫ y in J u H, W w u H y) = H * mass w := by
  rw [← scaled _ u hH]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => hw.zero hH hx

lemma contF (K : ℕ) (a : ℕ → ℂ) : Continuous (F K a) := by
  unfold F E
  fun_prop

lemma contDefect (hb : Continuous B) (K : ℕ) (a : ℕ → ℂ) :
    Continuous (defect B K a) := by
  have h := contF K a
  unfold defect E
  fun_prop

lemma int_energy {v : ℝ → ℝ} {f : ℝ → ℂ} (hv : Continuous v) (hs : HasCompactSupport v)
    (hf : Continuous f) : Integrable (fun y => v y * ‖f y‖^2) :=
  (hv.mul (hf.norm.pow 2)).integrable_of_hasCompactSupport hs.mul_right

lemma nn_energy (hw : Window w) (u H : ℝ) (f : ℝ → ℂ) : 0 ≤ energy (W w u H) f :=
  integral_nonneg fun y => mul_nonneg (hw.nn _ _ y) (sq_nonneg _)

lemma dY (hb : ∀ n : ℕ, ContDiff ℝ n B) (y : ℝ) :
    HasDerivAt (Y B) (-iteratedDeriv 2 B y * Y B y) y := by
  have h : HasDerivAt (fun t => -deriv B t) (-iteratedDeriv 2 B y) y := by
    simpa only [iteratedDeriv_one] using
      (SixteenModel.iteratedDeriv_succ_hasDerivAt (n := 1) (hb 2) y).fun_neg
  exact h.exp.congr_deriv (by unfold Y; ring)

lemma Slice.ycont (h : Slice D X u H B) : Continuous (Y B) :=
  continuous_exp.comp ((h.smooth 2).continuous_deriv (by norm_num)).neg

lemma Slice.ymono (h : Slice D X u H B) : StrictMonoOn (Y B) (J u H) :=
  (SixteenSP.scan_deriv_bounds h.smooth h.xp h.hp h.bounds
    (by linarith [h.lo,h.xp] : X/2 ≤ Y B u) h.hi).1

lemma Slice.left (h : Slice D X u H B) : u ∈ J u H := ⟨le_rfl,by linarith [h.hp]⟩

lemma Slice.right (h : Slice D X u H B) : u+H ∈ J u H := ⟨by linarith [h.hp],le_rfl⟩

lemma Slice.range (h : Slice D X u H B) {y : ℝ} (hy : y ∈ J u H) :
    X ≤ Y B y ∧ Y B y ≤ 2*X :=
  ⟨h.lo.trans (h.ymono.monotoneOn h.left hy hy.1),(h.ymono.monotoneOn hy h.right hy.2).trans h.hi⟩

lemma Slice.sub (h : Slice D X u H B) {v L : ℝ} (hl : 0 < L) (hv : u ≤ v) (hr : v+L ≤ u+H) :
    Slice D X v L B := by
  have hs : J v L ⊆ J u H := Set.Icc_subset_Icc hv hr
  exact ⟨h.xp,hl,h.smooth,fun y hy => h.bounds y (hs hy),
    fun j hj y hy => h.jets j hj y (hs hy),(h.range (hs ⟨le_rfl,by linarith⟩)).1,
    (h.range (hs ⟨by linarith,le_rfl⟩)).2⟩

end
end Sixteen
