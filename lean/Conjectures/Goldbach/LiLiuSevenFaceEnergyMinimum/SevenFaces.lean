import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Seven row classes for the squarefree divisor-weight upper sieve.
Coordinate order is A, B, C, AB, AC, BC, ABC. Numerical coefficients
in this file are class multiplicities; their arithmetic origin must be
checked separately. All statements below are about real weights.
-/

noncomputable section

namespace GoldbachSevenFaces

structure Seven where
  a : ℝ
  b : ℝ
  c : ℝ
  ab : ℝ
  ac : ℝ
  bc : ℝ
  abc : ℝ

def Positive (m : Seven) : Prop :=
  0 < m.a ∧ 0 < m.b ∧ 0 < m.c ∧ 0 < m.ab ∧ 0 < m.ac ∧ 0 < m.bc ∧ 0 < m.abc

def alternating (f : Seven) : ℝ :=
  f.a + f.b + f.c - f.ab - f.ac - f.bc + f.abc

def reciprocalMass (m : Seven) : ℝ :=
  1/m.a + 1/m.b + 1/m.c + 1/m.ab + 1/m.ac + 1/m.bc + 1/m.abc

def energy (m f : Seven) : ℝ :=
  m.a*f.a^2 + m.b*f.b^2 + m.c*f.c^2 + m.ab*f.ab^2 +
    m.ac*f.ac^2 + m.bc*f.bc^2 + m.abc*f.abc^2

/-- The factor 1 has weight one. The last argument is the weight of ABC. -/
def divisorRows (a b c ab ac bc abc : ℝ) : Seven :=
  ⟨1+a, 1+b, 1+c, 1+a+b+ab, 1+a+c+ac, 1+b+c+bc,
   1+a+b+c+ab+ac+bc+abc⟩

theorem alternating_rows (a b c ab ac bc abc : ℝ) :
    alternating (divisorRows a b c ab ac bc abc) = 1 + abc := by
  dsimp [alternating, divisorRows]
  ring

/-- All vectors on the alternating hyperplane come from the six allowed weights. -/
theorem realizable (f : Seven) (h : alternating f = 1) :
    ∃ a b c ab ac bc : ℝ, divisorRows a b c ab ac bc 0 = f := by
  rcases f with ⟨a, b, c, ab, ac, bc, abc⟩
  change a + b + c - ab - ac - bc + abc = 1 at h
  refine ⟨a-1, b-1, c-1, ab-a-b+1, ac-a-c+1, bc-b-c+1, ?_⟩
  unfold divisorRows
  congr 1 <;> linarith only [h]

private theorem row_lower (m x k : ℝ) (hm : 0 < m) :
    2*k*x - k^2*(1/m) ≤ m*x^2 := by
  have hp := div_nonneg (sq_nonneg (m*x-k)) hm.le
  calc
    2*k*x - k^2*(1/m) ≤ 2*k*x - k^2*(1/m) + (m*x-k)^2/m :=
      le_add_of_nonneg_right hp
    _ = m*x^2 := by field_simp [ne_of_gt hm]; ring

private theorem row_lower_neg (m x k : ℝ) (hm : 0 < m) :
    -(2*k*x) - k^2*(1/m) ≤ m*x^2 := by
  calc
    -(2*k*x) - k^2*(1/m) = 2*k*(-x) - k^2*(1/m) := by ring
    _ ≤ m*(-x)^2 := row_lower m (-x) k hm
    _ = m*x^2 := by ring

/-- Dual square-completion certificate. k may be negative or zero. -/
theorem dual (m f : Seven) (k : ℝ) (hm : Positive m) :
    2*k*alternating f - k^2*reciprocalMass m ≤ energy m f := by
  obtain ⟨ha, hb, hc, hab, hac, hbc, habc⟩ := hm
  let rhs := add_le_add
    (add_le_add
      (add_le_add
        (add_le_add
          (add_le_add
            (add_le_add (row_lower _ f.a k ha) (row_lower _ f.b k hb))
            (row_lower _ f.c k hc))
          (row_lower_neg _ f.ab k hab))
        (row_lower_neg _ f.ac k hac))
      (row_lower_neg _ f.bc k hbc))
    (row_lower _ f.abc k habc)
  unfold alternating reciprocalMass energy
  refine le_trans ?_ rhs
  apply le_of_eq
  ring

theorem lower_of_alternating (m f : Seven) (k : ℝ) (hm : Positive m)
    (hf : alternating f = 1) (hk : k * reciprocalMass m = 1) :
    k ≤ energy m f := by
  calc
    k = 2*k*alternating f - k*(k*reciprocalMass m) := by rw [hf, hk]; ring
    _ = 2*k*alternating f - k^2*reciprocalMass m := by ring
    _ ≤ energy m f := dual m f k hm

def optimalRows (m : Seven) (k : ℝ) : Seven :=
  ⟨k/m.a, k/m.b, k/m.c, -k/m.ab, -k/m.ac, -k/m.bc, k/m.abc⟩

theorem optimal_alternating (m : Seven) (k : ℝ) :
    alternating (optimalRows m k) = k * reciprocalMass m := by
  dsimp [alternating, optimalRows, reciprocalMass]
  ring

private theorem square_term (m k : ℝ) (h : 0 < m) :
    m*(k/m)^2 = k^2*(1/m) := by
  field_simp [ne_of_gt h]

private theorem negative_square_term (m k : ℝ) (h : 0 < m) :
    m*((-k)/m)^2 = k^2*(1/m) := by
  calc
    m*((-k)/m)^2 = m*(k/m)^2 := by ring
    _ = k^2*(1/m) := square_term m k h

theorem optimal_energy (m : Seven) (k : ℝ) (hm : Positive m) :
    energy m (optimalRows m k) = k^2*reciprocalMass m := by
  obtain ⟨ha, hb, hc, hab, hac, hbc, habc⟩ := hm
  dsimp [energy, optimalRows, reciprocalMass]
  rw [square_term _ k ha, square_term _ k hb, square_term _ k hc,
      negative_square_term _ k hab, negative_square_term _ k hac,
      negative_square_term _ k hbc, square_term _ k habc]
  ring

/-- Attainment by admissible formal divisor weights (ABC weight zero). -/
theorem attained (m : Seven) (k : ℝ) (hm : Positive m)
    (hk : k * reciprocalMass m = 1) :
    ∃ a b c ab ac bc : ℝ, energy m (divisorRows a b c ab ac bc 0) = k := by
  have h := (optimal_alternating m k).trans hk
  obtain ⟨a, b, c, ab, ac, bc, hrep⟩ := realizable (optimalRows m k) h
  refine ⟨a, b, c, ab, ac, bc, ?_⟩
  rw [hrep, optimal_energy _ _ hm]
  calc
    k^2*reciprocalMass m = k*(k*reciprocalMass m) := by ring
    _ = k := by rw [hk, mul_one]

def counts32768 : Seven := ⟨224,76,16,68,26,14,4⟩
def counts32772 : Seven := ⟨154,82,52,33,20,10,4⟩

/-- Exact local minimum on the seven selected classes. -/
def ExactMinimum (m : Seven) (k : ℝ) : Prop :=
  (∀ a b c ab ac bc : ℝ, k ≤ energy m (divisorRows a b c ab ac bc 0)) ∧
  ∃ a b c ab ac bc : ℝ, energy m (divisorRows a b c ab ac bc 0) = k

theorem exactMinimum (m : Seven) (k : ℝ) (hm : Positive m)
    (hk : k * reciprocalMass m = 1) : ExactMinimum m k := by
  constructor
  · intro a b c ab ac bc
    refine lower_of_alternating _ _ k hm ?_ hk
    simpa using alternating_rows a b c ab ac bc 0
  · exact attained m k hm hk

theorem first_exact : ExactMinimum counts32768 (940576 / 427697) := by
  apply exactMinimum
  · norm_num [Positive, counts32768]
  · norm_num [reciprocalMass, counts32768]

theorem second_exact : ExactMinimum counts32772 (2462460 / 1152979) := by
  apply exactMinimum
  · norm_num [Positive, counts32772]
  · norm_num [reciprocalMass, counts32772]

theorem first_gt_two (a b c ab ac bc : ℝ) :
    2 < energy counts32768 (divisorRows a b c ab ac bc 0) :=
  lt_of_lt_of_le (by norm_num : (2 : ℝ) < 940576 / 427697)
    (first_exact.1 a b c ab ac bc)

theorem second_gt_two (a b c ab ac bc : ℝ) :
    2 < energy counts32772 (divisorRows a b c ab ac bc 0) :=
  lt_of_lt_of_le (by norm_num : (2 : ℝ) < 2462460 / 1152979)
    (second_exact.1 a b c ab ac bc)

/-- Seven-class energy over the rational coefficient field used by the frozen task.
The triple column is included here, so its disappearance must be justified. -/
def rationalEnergy (w : ℕ →₀ ℚ) (r s t : ℕ)
    (ma mb mc mab mac mbc mabc : ℚ) : ℚ :=
  let v := w 1
  let a := w r
  let b := w s
  let c := w t
  let ab := w (r*s)
  let ac := w (r*t)
  let bc := w (s*t)
  let abc := w (r*s*t)
  ma*(v+a)^2 + mb*(v+b)^2 + mc*(v+c)^2 + mab*(v+a+b+ab)^2 +
    mac*(v+a+c+ac)^2 + mbc*(v+b+c+bc)^2 + mabc*(v+a+b+c+ab+ac+bc+abc)^2

theorem cast_rationalEnergy (w : ℕ →₀ ℚ) (r s t : ℕ)
    (ma mb mc mab mac mbc mabc : ℚ) (hw : w 1 = 1) :
    (rationalEnergy w r s t ma mb mc mab mac mbc mabc : ℝ) =
      energy ⟨ma, mb, mc, mab, mac, mbc, mabc⟩
        (divisorRows (w r) (w s) (w t) (w (r*s)) (w (r*t)) (w (s*t)) (w (r*s*t))) := by
  simp [rationalEnergy, energy, divisorRows, hw, pow_two]

private theorem beyond_bound_zero {w : ℕ →₀ ℚ} {n d : ℕ}
    (hs : ∀ i ∈ w.support, i^2 ≤ n) (hd : n < d^2) : w d = 0 := by
  by_contra h
  exact (not_le_of_gt hd) (hs d (Finsupp.mem_support_iff.mpr h))

theorem first_rational_gt_two (w : ℕ →₀ ℚ) (hw : w 1 = 1)
    (hs : ∀ i ∈ w.support, i^2 ≤ 32768) :
    2 < rationalEnergy w 3 5 13 224 76 16 68 26 14 4 := by
  have ht : w (3*5*13) = 0 := beyond_bound_zero hs (by norm_num)
  have he := first_gt_two (w 3) (w 5) (w 13) (w (3*5)) (w (3*13)) (w (5*13))
  have hr : (2 : ℝ) < (rationalEnergy w 3 5 13 224 76 16 68 26 14 4 : ℝ) := by
    rw [cast_rationalEnergy w 3 5 13 224 76 16 68 26 14 4 hw, ht]
    simpa [counts32768] using he
  exact_mod_cast hr

theorem second_rational_gt_two (w : ℕ →₀ ℚ) (hw : w 1 = 1)
    (hs : ∀ i ∈ w.support, i^2 ≤ 32772) :
    2 < rationalEnergy w 5 7 11 154 82 52 33 20 10 4 := by
  have ht : w (5*7*11) = 0 := beyond_bound_zero hs (by norm_num)
  have he := second_gt_two (w 5) (w 7) (w 11) (w (5*7)) (w (5*11)) (w (7*11))
  have hr : (2 : ℝ) < (rationalEnergy w 5 7 11 154 82 52 33 20 10 4 : ℝ) := by
    rw [cast_rationalEnergy w 5 7 11 154 82 52 33 20 10 4 hw, ht]
    simpa [counts32772] using he
  exact_mod_cast hr

end GoldbachSevenFaces
