import Mathlib
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin Filter

noncomputable section
namespace FruitG1Affine.Reduction

def Region (q : ℕ) (u v : ℝ) : Prop :=
  1/3 ≤ u ∧ u ≤ v ∧ v ≤ 4*u-1 ∧ v ≤ (3-2*u)/5 ∧
    (if q = 625 then 1 ≤ 5*v-3*u else 3/8 ≤ v)

def Near (q : ℕ) (τ : ℝ) (n N m d : ℕ) : Prop :=
  0 < N ∧ N ≤ n ∧ n ≤ 2*N ∧ 2 ≤ m ∧ m ≤ N ∧ d < m ∧
    ∃ u v : ℝ, Region q u v ∧ |(d:ℝ)/N-u| ≤ τ ∧ |1-(m:ℝ)/N-v| ≤ τ

variable {F : Type} [Field F]

def enc (n : ℕ) (x : Fin n → F) : F[X] :=
  X^n + ∑ i : Fin n, C (x i) * X^(i:ℕ)

def Good (n : ℕ) (s : Fˣ) (h : F[X]) : Prop :=
  h ≠ 0 ∧ h - C (1-(s:F)) * X^n ∈ degreeLT F n

def coords (F : Type) [Field F] (n : ℕ) : (Fin n → F) ≃ M F n :=
  (degreeLTEquiv F n).symm.toEquiv.trans (monicEquivDegreeLT (R := F) n).symm

theorem coords_val (n : ℕ) (x : Fin n → F) : (coords F n x).val = enc n x := by
  change X^n + ∑ i : Fin n, monomial (i:ℕ) (x i) = _
  simp only [enc, C_mul_X_pow_eq_monomial]

theorem solve_unit {U h g : F[X]} (hu : IsCoprime U g) (hh : IsCoprime h g) :
    ∃ a : F[X], IsCoprime a g ∧ g ∣ U*a-h := by
  obtain ⟨r, t, e⟩ := hu
  have hd : g ∣ U*(r*h)-h := by
    refine ⟨-(t*h), ?_⟩
    linear_combination h * e
  have hc : IsCoprime (U*(r*h)) g := by
    obtain ⟨c, eq⟩ := hd
    rw [sub_eq_iff_eq_add'.mp eq]
    exact hh.add_mul_left_left _
  exact ⟨r*h, (IsCoprime.mul_left_iff.mp hc).2, hd⟩

theorem unit_congr {U a h g : F[X]} (hu : IsCoprime U g) (ha : g ∣ U*a-h) (x : F[X]) :
    g ∣ U*x - h ↔ g ∣ x - a := by
  constructor
  · intro hx
    apply hu.symm.dvd_of_dvd_mul_left
    rw [mul_sub, ← sub_sub_sub_cancel_right _ _ h]
    exact dvd_sub hx ha
  · intro hx
    have hz := dvd_mul_of_dvd_right hx U
    rw [mul_sub] at hz
    simpa only [sub_add_sub_cancel] using dvd_add hz ha

variable [Fintype F]

def sing (h : F[X]) : ℝ :=
  let q : ℝ := Fintype.card F
  ∏' π : {P : F[X] // P.Monic ∧ Irreducible P},
    if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
    else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2

theorem sing_eq (h : F[X]) : sing h = singularSeries F h := by
  unfold sing singularSeries
  apply tprod_congr
  intro π
  simp only [singularLocalFactor, polyNorm, if_neg π.property.2.ne_zero, Nat.cast_pow]

def count (n : ℕ) (s : Fˣ) (h : F[X]) : ℕ :=
  ((Finset.univ : Finset (Fin n → F)).filter
    (fun x => Irreducible (enc n x) ∧ Irreducible (C (s:F)*enc n x+h))).card

def rel (n : ℕ) (s : Fˣ) (h : F[X]) : ℝ :=
  |(n:ℝ)^2 * (count n s h:ℝ) / ((Fintype.card F:ℝ)^n*sing h) - 1|

def productSum (d b : ℕ) (g U h : F[X]) : ℂ :=
  ∑ B : M F b, (OddTwin.moebius F B.val : ℂ) *
    ∑ J : M F d, if g ∣ U*(J.val*B.val)-h then (1 : ℂ) else 0

def productReal (N m d : ℕ) (g h T L : F[X]) : ℝ :=
  (∑ J : Fin d → F, ∑ B : Fin (N-d) → F,
    if g ∣ T*L*(enc _ J * enc _ B)-h then (OddTwin.moebius F (enc _ B):ℝ) else 0) /
       (Fintype.card F:ℝ)^(N-m)

theorem productSum_congr (d b : ℕ) {U g a h : F[X]} (hu : IsCoprime U g)
    (ha : g ∣ U*a-h) : productSum d b g U h = productSum d b g 1 a := by
  simp only [productSum, unit_congr hu ha, one_mul]

theorem productSum_eq (N d : ℕ) (g U h : F[X]) :
    productSum d (N-d) g U h =
      ((∑ J : Fin d → F, ∑ B : Fin (N-d) → F,
        if g ∣ U*(enc _ J * enc _ B)-h then (OddTwin.moebius F (enc _ B):ℝ) else 0 : ℝ) : ℂ) := by
  unfold productSum
  rw [← Equiv.sum_comp (coords F (N-d)), sum_comm (f := fun J B =>
    if g ∣ U*(enc d J * enc (N-d) B)-h then (OddTwin.moebius F (enc (N-d) B):ℝ) else 0),
    Complex.ofReal_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [← Equiv.sum_comp (coords F d), mul_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun J _ => ?_
  simp only [coords_val, mul_ite, mul_one, mul_zero, apply_ite Complex.ofReal,
    Complex.ofReal_intCast, Complex.ofReal_zero]

theorem abs_productReal (N m d : ℕ) (g h T L : F[X]) :
    |productReal N m d g h T L| =
    ‖productSum d (N-d) g (T*L) h‖ / (Fintype.card F:ℝ)^(N-m) := by
  rw [productReal, productSum_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card F:ℝ)^(N-m))]

def Fits (τ : ℝ) (n N m d : ℕ) (g h : F[X]) : Prop :=
  Near (Fintype.card F) τ n N m d ∧ 2*d ≤ N ∧ g.Monic ∧ Squarefree g ∧
    g.natDegree = m ∧ IsCoprime h g

def Small (τ δ : ℝ) (n : ℕ) (h : F[X]) : Prop :=
  ∀ (N m d : ℕ) (g : F[X]), Fits τ n N m d g h →
    ∀ a : F[X], IsCoprime a g →
      ‖productSum d (N-d) g 1 a‖ ≤
        (Fintype.card F:ℝ)^(-δ*(n:ℝ)) * (Fintype.card F:ℝ)^(N-m)

theorem Small.scaled {τ δ : ℝ} {n N m d : ℕ} {g h U : F[X]}
    (hs : Small τ δ n h) (hfit : Fits τ n N m d g h) (hu : IsCoprime U g) :
    ‖productSum d (N-d) g U h‖ ≤
      (Fintype.card F:ℝ)^(-δ*(n:ℝ)) * (Fintype.card F:ℝ)^(N-m) := by
  obtain ⟨a, ha, eq⟩ := solve_unit hu hfit.2.2.2.2.2
  rw [productSum_congr _ _ hu eq]
  exact hs N m d g hfit a ha

theorem Small.mul {τ δ : ℝ} {n : ℕ} {h : F[X]} (hs : Small τ δ n h) (U : F[X]) :
    Small τ δ n (U*h) := by
  rintro N m d g ⟨hn, hd, hm, hsq, hdeg, hh⟩
  exact hs N m d g ⟨hn, hd, hm, hsq, hdeg, (IsCoprime.mul_left_iff.mp hh).2⟩

def Sieved (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ τ ε δ : ℝ, 0 < τ → 0 < ε → 0 < δ →
    ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : F[X]), Good n s h → Small τ δ n h → rel n s h ≤ ε

end FruitG1Affine.Reduction
end
end
