import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Closure04
import Mathlib
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic

section
namespace AffineHighRatio

open Polynomial OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open scoped Classical

variable {F : Type*} [Field F] {M D x y : F[X]}

noncomputable def leadUnit (M : F[X]) : F[X] := C M.leadingCoeff⁻¹

theorem leadUnit_unit (hm : M ≠ 0) : IsUnit (leadUnit M) :=
  Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hm)))

theorem normalized (hm : M ≠ 0) : normalize M = leadUnit M * M := by
  have h : (leadUnit M * M).Monic := by
    show (leadUnit M * M).leadingCoeff = 1
    rw [leadingCoeff_mul, leadUnit, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hm)]
  simpa only [normalize_mul, (normalize_eq_one.mpr (leadUnit_unit hm)), one_mul] using
    h.normalize_eq_self

noncomputable def e (ψ : AddChar F ℂ) (M x : F[X]) : ℂ :=
  residueChar F ψ (normalize M) (leadUnit M * x)

theorem e_monic (ψ : AddChar F ℂ) (hm : M.Monic) (x : F[X]) :
    e ψ M x = residueChar F ψ M x := by
  rw [e, hm.normalize_eq_self, leadUnit, hm.leadingCoeff, inv_one, map_one, one_mul]

theorem e_laurent (ψ : AddChar F ℂ) (hm : M ≠ 0) (x : F[X]) :
    e ψ M x = ψ ((atInfinity F x / atInfinity F M).coeff 1) := by
  rw [e, residueChar, residueCoeff_eq_laurent_atInfinity F (monic_normalize hm),
    normalized hm, map_mul, map_mul, mul_div_mul_left _ _ (atInfinity_ne_zero' (leadUnit_unit hm).ne_zero)]

theorem e_scale (ψ : AddChar F ℂ) (hm : M ≠ 0) (hd : D ≠ 0) (x : F[X]) :
    e ψ (M*D) (x*D) = e ψ M x := by
  rw [e_laurent ψ (mul_ne_zero hm hd), e_laurent ψ hm,
    map_mul, map_mul, mul_div_mul_right _ _ (atInfinity_ne_zero' hd)]

theorem e_add (ψ : AddChar F ℂ) (M x y : F[X]) :
    e ψ M (x+y) = e ψ M x * e ψ M y := by
  rw [e, mul_add, residueChar_add]
  rfl

theorem e_congr (ψ : AddChar F ℂ) (hm : M ≠ 0) (hd : M ∣ x-y) :
    e ψ M x = e ψ M y := by
  apply OddTwin.Char3ReflectionEngine.residueChar_eq_of_dvd_sub ψ (monic_normalize hm)
  rw [← mul_sub, normalized hm]
  exact mul_dvd_mul_left _ hd

theorem e_orthogonal [Fintype F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hm : M ≠ 0) (x : F[X]) :
    (∑ b : V F M.natDegree, e ψ M (b.val*x)) =
      if M ∣ x then (Fintype.card F : ℂ)^M.natDegree else 0 := by
  have h : normalize M ∈ OddTwin.M F M.natDegree := ⟨monic_normalize hm, natDegree_normalize⟩
  have hd : normalize M ∣ leadUnit M*x ↔ M ∣ x := by
    rw [normalized hm, mul_dvd_mul_iff_left (leadUnit_unit hm).ne_zero]
  simp only [e, mul_left_comm (leadUnit M), sum_V_residueChar_eq_ite ψ hψ h, hd]

noncomputable def kl [Fintype F] (ψ : AddChar F ℂ) (M a b : F[X]) : ℂ :=
  polyKloostermanSum ψ (normalize M) (leadUnit M * a) (leadUnit M * b)

theorem kl_monic [Fintype F] (ψ : AddChar F ℂ) (hm : M.Monic) (a b : F[X]) :
    kl ψ M a b = polyKloostermanSum ψ M a b := by
  rw [kl, hm.normalize_eq_self, leadUnit, hm.leadingCoeff, inv_one, map_one, one_mul, one_mul]

theorem coprime_norm (hm : M ≠ 0) :
    IsCoprime x (normalize M) ↔ IsCoprime x M := by
  rw [normalized hm, IsCoprime.mul_right_iff]
  obtain ⟨d, hd⟩ := ((leadUnit_unit hm).dvd : leadUnit M ∣ (1 : F[X]))
  exact and_iff_right ⟨0, d, by rw [zero_mul, zero_add, mul_comm, ← hd]⟩

theorem modInv_norm (hm : M ≠ 0) (hx : IsCoprime x M) :
    M ∣ polyModInv (normalize M) x - polyModInv M x := by
  apply dvd_sub_polyModInv_of_mul_sub_one hx
  have hd := dvd_mul_polyModInv_sub_one ((coprime_norm hm).mpr hx)
  exact (show M ∣ normalize M by rw [normalized hm]; exact dvd_mul_left _ _).trans hd

end AffineHighRatio
end

section
namespace AffineHighRatio

variable {R : Type*} [CommRing R] [IsDomain R]
variable {A B L s u v i j x y : R}

def Pair (A B L s u v x y : R) : Prop :=
  A * x = B - s * u ∧ B * y = A + s * v ∧ s * L ∣ x * y - 1

theorem forward (hA : A ≠ 0) (hB : B ≠ 0)
    (hi : L*A ∣ i*u-1) (hj : L*B ∣ j*v-1) (h : L*A*B ∣ B*i-A*j-s) :
    ∃ x y, Pair A B L s u v x y := by
  obtain ⟨b, hb⟩ := hi
  obtain ⟨c, hc⟩ := hj
  obtain ⟨t, ht⟩ := h
  let x := j*u + L*B*(t*u-b)
  let y := i*v - L*A*(c+t*v)
  have hx : A*x = B-s*u := by
    dsimp only [x]
    linear_combination B * hb - u * ht
  have hy : B*y = A+s*v := by
    dsimp only [y]
    linear_combination A * hc + v * ht
  have hdet : B*v-A*u-s*u*v = L*A*B*(u*v*t-b*v+c*u) := by
    linear_combination u * v * ht - B * v * hb + A * u * hc
  refine ⟨x, y, hx, hy, u*v*t-b*v+c*u, ?_⟩
  apply mul_left_cancel₀ (mul_ne_zero hA hB)
  calc
    _ = (A*x)*(B*y) - A*B := by ring
    _ = s*(B*v-A*u-s*u*v) := by rw [hx, hy]; ring
    _ = _ := by rw [hdet]; ring

theorem cross (hs : s ≠ 0) (hp : Pair A B L s u v x y) :
    ∃ t, x*v-u = B*L*t ∧ v-y*u = A*L*t := by
  obtain ⟨hx, hy, t, ht⟩ := hp
  refine ⟨t, ?_, ?_⟩
  · apply mul_left_cancel₀ hs
    linear_combination B * ht - x * hy - hx
  · apply mul_left_cancel₀ hs
    linear_combination A * ht - hy - y * hx

theorem units (hs : s ≠ 0) (hab : IsCoprime A B)
    (hp : Pair A B L s u v x y) (hu : IsCoprime u L) :
    IsCoprime u (L*A) ∧ IsCoprime v (L*B) := by
  obtain ⟨a, b, hh⟩ := hab
  obtain ⟨t, ht, _⟩ := cross hs hp
  have hv : IsCoprime v L := by
    obtain ⟨r, z, hz⟩ := hu
    exact ⟨r*x, z-r*B*t, by linear_combination hz + r * ht⟩
  have hua : IsCoprime u A :=
    ⟨b*s, a+b*x, by linear_combination hh + b * hp.1⟩
  have hvb : IsCoprime v B :=
    ⟨-a*s, b+a*y, by linear_combination hh + a * hp.2.1⟩
  exact ⟨hu.mul_right hua, hv.mul_right hvb⟩

theorem backward (hs : s ≠ 0) (hp : Pair A B L s u v x y)
    (hi : L*A ∣ i*u-1) (hj : L*B ∣ j*v-1) :
    L*A*B ∣ B*i-A*j-s := by
  obtain ⟨b, hb⟩ := hi
  obtain ⟨c, hc⟩ := hj
  obtain ⟨t, ht, _⟩ := cross hs hp
  have hv : IsCoprime (L*B) v := ⟨-c, j, by linear_combination hc⟩
  have hd : L*B ∣ i*x-j+s*L*b := by
    apply hv.dvd_of_dvd_mul_left
    refine ⟨i*t-c+b*y, ?_⟩
    linear_combination i * ht + hb - hc - L * b * hp.2.1
  obtain ⟨a, ha⟩ := hd
  refine ⟨a, ?_⟩
  linear_combination A * ha - i * hp.1 + s * hb

theorem same_class {x' u' : R} (hs : s ≠ 0) (hA : A ≠ 0)
    (hx : A*x = B-s*u) (hx' : A*x' = B-s*u') :
    s*L ∣ x-x' ↔ L*A ∣ u-u' := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    apply mul_left_cancel₀ hs
    linear_combination hx - hx' - A * hc
  · rintro ⟨c, hc⟩
    refine ⟨-c, ?_⟩
    apply mul_left_cancel₀ hA
    linear_combination hx - hx' - s * hc

omit [IsDomain R] in
theorem phase (hp : Pair A B L s u v x y) :
    s*(B*u-A*v) = B^2+A^2-A*B*(x+y) := by
  linear_combination B * hp.1 + A * hp.2.1

theorem same_pair {u' v' x' y' : R}
    (hs : s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hp : Pair A B L s u v x y) (hq : Pair A B L s u' v' x' y') :
    (s*L ∣ x-x' ∧ s*L ∣ y-y') ↔ (L*A ∣ u-u' ∧ L*B ∣ v-v') := by
  have hy : B*y = A - s*(-v) := by rw [hp.2.1]; ring
  have hy' : B*y' = A - s*(-v') := by rw [hq.2.1]; ring
  rw [same_class hs hA hp.1 hq.1, same_class hs hB hy hy']
  rw [show -v - -v' = -(v-v') by ring, dvd_neg]

def Shift (A B L s u v : R) : Prop :=
  ∃ i j, L*A ∣ i*u-1 ∧ L*B ∣ j*v-1 ∧ L*A*B ∣ B*i-A*j-s

def Ratio (A B L s x y : R) : Prop :=
  s*L ∣ x*y-1 ∧ ∃ u, A*x = B-s*u ∧ IsCoprime u L

theorem shift_iff (hs : s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hab : IsCoprime A B) :
    Shift A B L s u v ↔ ∃ x y, Pair A B L s u v x y ∧ IsCoprime u L := by
  constructor
  · rintro ⟨i, j, hi, hj, h⟩
    obtain ⟨x, y, hp⟩ := forward hA hB hi hj h
    obtain ⟨z, hz⟩ := hi
    exact ⟨x, y, hp, i, -A*z, by linear_combination hz⟩
  · rintro ⟨x, y, hp, hu⟩
    obtain ⟨⟨i, b, hi⟩, ⟨j, c, hj⟩⟩ := units hs hab hp hu
    have hi' : L*A ∣ i*u-1 := ⟨-b, by linear_combination hi⟩
    have hj' : L*B ∣ j*v-1 := ⟨-c, by linear_combination hj⟩
    exact ⟨i, j, hi', hj', backward hs hp hi' hj'⟩

omit [IsDomain R] in
theorem ratio_iff :
    Ratio A B L s x y ↔ ∃ u v, Pair A B L s u v x y ∧ IsCoprime u L := by
  constructor
  · rintro ⟨h, u, hx, hu⟩
    obtain ⟨t, ht⟩ := h
    refine ⟨u, A*L*t + u*y, ⟨hx, ?_, t, ht⟩, hu⟩
    linear_combination A * ht - y * hx
  · rintro ⟨u, v, hp, hu⟩
    exact ⟨hp.2.2, u, hp.1, hu⟩

omit [IsDomain R] in
theorem Shift.move {u' v' : R} (h : Shift A B L s u v)
    (hu : L*A ∣ u-u') (hv : L*B ∣ v-v') : Shift A B L s u' v' := by
  obtain ⟨i, j, hi, hj, ht⟩ := h
  obtain ⟨b, hb⟩ := hi
  obtain ⟨c, hc⟩ := hj
  obtain ⟨p, hp⟩ := hu
  obtain ⟨q, hq⟩ := hv
  exact ⟨i, j, ⟨b-i*p, by linear_combination hb - i * hp⟩,
    ⟨c-j*q, by linear_combination hc - j * hq⟩, ht⟩

omit [IsDomain R] in
theorem Ratio.move {x' y' : R} (h : Ratio A B L s x y)
    (hx : s*L ∣ x-x') (hy : s*L ∣ y-y') : Ratio A B L s x' y' := by
  obtain ⟨⟨t, ht⟩, u, hu, b, c, hc⟩ := h
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  refine ⟨⟨t-p*y-q*x', ?_⟩, u+A*L*p, ?_, b, c-b*A*p, ?_⟩
  · linear_combination ht - y * hp - x' * hq
  · linear_combination hu - A * hp
  · linear_combination hc

end AffineHighRatio
end

section
namespace AffineHighCorner

def weight (a H r : ℝ) : ℝ :=
  min (4 * H) (min (2 * (a + H) - r) (max 0 (r + H - a)))

def gap (u v a s w : ℝ) : ℝ :=
  weight a (1 - u - v + s + w) (1 - u + w) -
    (a + 4 * (1 - u - v) - (1 - v) + w)

theorem ceiling_margins {u v a s w e : ℝ}
    (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hb : a + e ≤ 1 - v)
    (hl : 2 - 3 * u - v + e ≤ a)
    (hr : 2 * a + e ≤ 2 * (u + v - 1 / 2)) :
    e ≤ gap u v a s w := by
  unfold gap weight
  rw [le_sub_iff_add_le, le_min_iff, le_min_iff]
  refine ⟨by linarith, by linarith, ?_⟩
  exact le_trans (by linarith) (le_max_right _ _)

def usable (u v a e : ℝ) : Prop :=
  (1 - v) / 2 ≤ a ∧ a + e ≤ 1 - v ∧
    1 - u - v + e ≤ a ∧ 1 - v - a + e ≤ 1 - u ∧
    ∀ s w : ℝ, 0 ≤ s → 0 ≤ w → e ≤ gap u v a s w

theorem heavier {u v e a : ℝ}
    (he : 0 < e) (hu : 3 / 7 + e ≤ u) (huv : u ≤ v) (hv : 9 * v + 2 * u ≤ 5)
    (ha : (1 - v) / 2 ≤ a) (hb : a ≤ u + v - 1 / 2 - e) :
    usable u v a e := by
  refine ⟨ha, by linarith, by linarith, by linarith, fun s w hs hw => ?_⟩
  exact ceiling_margins hs hw (by linarith) (by linarith) (by linarith)

private theorem peel {m : Multiset ℝ} (hm : 0 < m.card) :
    ∃ a : ℝ, ∃ t : Multiset ℝ, m = a ::ₘ t := by
  induction m using Multiset.induction_on with
  | empty => simp at hm
  | @cons a t _ => exact ⟨a, t, rfl⟩

private theorem sum_nonneg {m : Multiset ℝ} (hm : ∀ a ∈ m, 0 ≤ a) : 0 ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih =>
    rw [Multiset.sum_cons]
    exact add_nonneg (hm a (by simp)) (ih fun b hb => hm b (by simp [hb]))

theorem split_even {u v e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 100)
    (hu : 3 / 7 + e ≤ u) (huv : u ≤ v) (hv : 9 * v + 2 * u ≤ 5)
    (m : Multiset ℝ) (hm : m.sum = 1 - v)
    (hmin : ∀ a ∈ m, 1 - 2 * u - e ≤ a) (hpar : Even m.card) :
    (∃ A B : Multiset ℝ, m = A + B ∧ usable u v A.sum e) ∨
    (∃ z y : ℝ, m = {z, y} ∧ z ≤ y ∧
      1 - 2 * u - e ≤ z ∧ z ≤ 3 / 2 - u - 2 * v + e) := by
  have hpos : 0 < m.card := by
    by_contra! h
    have hz : m = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [hz, Multiset.sum_zero] at hm
    linarith
  obtain ⟨k, hk⟩ := hpar
  obtain ⟨x, m₁, rfl⟩ := peel hpos
  rw [Multiset.card_cons] at hk
  obtain ⟨y, m₂, rfl⟩ := peel (show 0 < m₁.card by omega)
  rw [Multiset.card_cons] at hk
  have hx := hmin x (by simp)
  have hy := hmin y (by simp)
  by_cases hempty : m₂ = 0
  · subst m₂
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hm
    rcases le_total x y with hxy | hyx
    · by_cases hx' : x ≤ 3 / 2 - u - 2 * v + e
      · exact Or.inr ⟨x, y, rfl, hxy, hx, hx'⟩
      left
      refine ⟨{y}, {x}, by simp [add_comm], ?_⟩
      rw [Multiset.sum_singleton]
      exact heavier he hu huv hv (by linarith) (by linarith)
    · by_cases hy' : y ≤ 3 / 2 - u - 2 * v + e
      · exact Or.inr ⟨y, x, Multiset.cons_swap _ _ _, hyx, hy, hy'⟩
      left
      refine ⟨{x}, {y}, by simp, ?_⟩
      rw [Multiset.sum_singleton]
      exact heavier he hu huv hv (by linarith) (by linarith)
  have hcard : 0 < m₂.card := Multiset.card_pos.mpr hempty
  obtain ⟨z, m₃, rfl⟩ := peel hcard
  rw [Multiset.card_cons] at hk
  obtain ⟨b, m₄, rfl⟩ := peel (show 0 < m₃.card by omega)
  have hz := hmin z (by simp)
  have hb := hmin b (by simp)
  have htail : 0 ≤ m₄.sum := sum_nonneg fun a ha =>
    le_trans (by linarith) (hmin a (by simp [ha]))
  simp only [Multiset.sum_cons] at hm
  have hxy : x ::ₘ y ::ₘ z ::ₘ b ::ₘ m₄ = (x ::ₘ y ::ₘ (0 : Multiset ℝ)) + (z ::ₘ b ::ₘ m₄) := by
    rw [Multiset.cons_add, Multiset.cons_add, zero_add]
  left
  rcases le_total (x + y) (z + (b + m₄.sum)) with h | h
  · refine ⟨z ::ₘ b ::ₘ m₄, x ::ₘ y ::ₘ 0, hxy.trans (add_comm _ _), ?_⟩
    simp only [Multiset.sum_cons]
    exact heavier he hu huv hv (by linarith) (by linarith)
  · refine ⟨x ::ₘ y ::ₘ 0, z ::ₘ b ::ₘ m₄, hxy, ?_⟩
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
    exact heavier he hu huv hv (by linarith) (by linarith)

end AffineHighCorner
end

section
namespace AffineHighRatio

open Polynomial Finset
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

noncomputable def residues (M : F[X]) : Finset F[X] :=
  (univ : Finset (OddTwin.V F M.natDegree)).image Subtype.val

private theorem mem_residues {M r : F[X]} (h : M ≠ 0) :
    r ∈ residues M ↔ r.degree < M.degree := by
  rw [degree_eq_natDegree h, residues]
  constructor
  · intro hr
    obtain ⟨x, _, rfl⟩ := mem_image.mp hr
    exact mem_degreeLT.mp x.property
  · intro hr
    exact mem_image.mpr ⟨⟨r, mem_degreeLT.mpr hr⟩, mem_univ _, rfl⟩

theorem residue_mem {M : F[X]} (h : M ≠ 0) (r : F[X]) :
    r % M ∈ residues M := (mem_residues h).mpr (degree_mod_lt r h)

omit [Fintype F] in
theorem residue_dvd (M r : F[X]) : M ∣ r - r % M := by
  have h : M * (r / M) + r % M = r := EuclideanDomain.div_add_mod r M
  exact ⟨r / M, by linear_combination -h⟩

theorem residue_ext {M f g : F[X]} (hm : M ≠ 0)
    (hf : f ∈ residues M) (hg : g ∈ residues M) (hd : M ∣ f - g) : f = g := by
  by_contra hne
  have hlt := max_lt ((mem_residues hm).mp hf) ((mem_residues hm).mp hg)
  exact (not_lt.mpr (degree_le_of_dvd hd (sub_ne_zero.mpr hne)))
    ((degree_sub_le _ _).trans_lt hlt)

private theorem residue_eq {M f g : F[X]} (hm : M ≠ 0)
    (hg : g ∈ residues M) (hd : M ∣ f - g) : f % M = g := by
  refine residue_ext hm (residue_mem hm f) hg ?_
  simpa using dvd_sub hd (residue_dvd M f)

omit [Fintype F] in
private theorem congr_of_eq {M f g : F[X]} (he : f % M = g % M) : M ∣ f - g := by
  have hf := residue_dvd M f
  rw [he] at hf
  simpa using dvd_sub hf (residue_dvd M g)

noncomputable def inversePairs (A B L s : F[X]) : Finset (F[X] × F[X]) :=
  ((residues (L*A)) ×ˢ (residues (L*B))).filter fun u => Shift A B L s u.1 u.2

noncomputable def ratioPairs (A B L s : F[X]) : Finset (F[X] × F[X]) :=
  ((residues (s*L)) ×ˢ (residues (s*L))).filter fun x => Ratio A B L s x.1 x.2

set_option maxHeartbeats 1000000 in
theorem sum_inverse_eq_sum_ratio {A B L s : F[X]}
    (hs : s ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hab : IsCoprime A B)
    {E : Type*} [AddCommMonoid E] (φ ψ : F[X] → F[X] → E)
    (hφ : ∀ u v x y : F[X], Pair A B L s u v x y → IsCoprime u L →
      φ u v = ψ (x % (s*L)) (y % (s*L))) :
    (∑ p ∈ inversePairs A B L s, φ p.1 p.2) = ∑ q ∈ ratioPairs A B L s, ψ q.1 q.2 := by
  have hxs := mul_ne_zero hs hL
  have hua := mul_ne_zero hL hA
  have hvb := mul_ne_zero hL hB
  have hw (p : F[X] × F[X]) (hp : p ∈ inversePairs A B L s) :
      ∃ x y, Pair A B L s p.1 p.2 x y ∧ IsCoprime p.1 L :=
    (shift_iff hs hA hB hab).mp (mem_filter.mp hp).2
  choose x y hxy using hw
  refine sum_bij (fun p hp => (x p hp % (s*L), y p hp % (s*L))) ?_ ?_ ?_ ?_
  · intro p hp
    have hrat : Ratio A B L s (x p hp) (y p hp) :=
      ratio_iff.mpr ⟨p.1, p.2, hxy p hp⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨residue_mem hxs _, residue_mem hxs _⟩,
      hrat.move (residue_dvd _ _) (residue_dvd _ _)⟩
  · intro p hp q hq he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    have h := (same_pair hs hA hB (hxy p hp).1 (hxy q hq).1).mp
      ⟨congr_of_eq he₁, congr_of_eq he₂⟩
    have h₁ := mem_product.mp (mem_filter.mp hp).1
    have h₂ := mem_product.mp (mem_filter.mp hq).1
    exact Prod.ext (residue_ext hua h₁.1 h₂.1 h.1) (residue_ext hvb h₁.2 h₂.2 h.2)
  · intro q hq
    have hmem := mem_product.mp (mem_filter.mp hq).1
    obtain ⟨u, v, hp, hu⟩ := ratio_iff.mp (mem_filter.mp hq).2
    have hh : Shift A B L s u v := (shift_iff hs hA hB hab).mpr ⟨_, _, hp, hu⟩
    let p := (u % (L*A), v % (L*B))
    have hdiv₁ : L*A ∣ u-p.1 := residue_dvd _ _
    have hdiv₂ : L*B ∣ v-p.2 := residue_dvd _ _
    have hmem' : p ∈ inversePairs A B L s :=
      mem_filter.mpr ⟨mem_product.mpr ⟨residue_mem hua _, residue_mem hvb _⟩,
        hh.move hdiv₁ hdiv₂⟩
    have h := (same_pair hs hA hB hp (hxy p hmem').1).mpr ⟨hdiv₁, hdiv₂⟩
    exact ⟨p, hmem', Prod.ext (residue_eq hxs hmem.1 (dvd_sub_comm.mp h.1))
      (residue_eq hxs hmem.2 (dvd_sub_comm.mp h.2))⟩
  · intro p hp
    exact hφ p.1 p.2 _ _ (hxy p hp).1 (hxy p hp).2

end AffineHighRatio
end

section
namespace AffineHighCorner

open Finset

theorem fourth_weighted {ι : Type*} (I : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ I, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ I, f i * g i‖ ^ 4 ≤ (I.card : ℝ) ^ 3 * ∑ i ∈ I, ‖g i‖ ^ 4 := by
  have hsum : ‖∑ i ∈ I, f i * g i‖ ≤ ∑ i ∈ I, ‖g i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf i hi)
  have hcs (b : ι → ℝ) : (∑ i ∈ I, b i) ^ 2 ≤ I.card * ∑ i ∈ I, b i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) b
  have h₂ : ‖∑ i ∈ I, f i * g i‖ ^ 2 ≤ I.card * ∑ i ∈ I, ‖g i‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans (hcs fun i => ‖g i‖)
  have h₄ := hcs fun i => ‖g i‖ ^ 2
  simp only [← pow_mul] at h₄
  calc
    _ = (‖∑ i ∈ I, f i * g i‖ ^ 2) ^ 2 := by ring
    _ ≤ (I.card * ∑ i ∈ I, ‖g i‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
    _ = (I.card : ℝ) ^ 2 * (∑ i ∈ I, ‖g i‖ ^ 2) ^ 2 := by rw [mul_pow]
    _ ≤ (I.card : ℝ) ^ 2 * (I.card * ∑ i ∈ I, ‖g i‖ ^ 4) :=
      mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)
    _ = _ := by ring

theorem fourth_sample {ι α : Type*} [Zero α] (I : Finset ι)
    (V M : Finset α) (U : α → Finset α) (row : α → α → α → ℂ)
    (c w : ι → α) (hV : 0 ∈ V)
    (hc : ∀ i ∈ I, c i ∈ M) (hw : ∀ i ∈ I, w i ∈ U (c i))
    (hi : ∀ i ∈ I, ∀ j ∈ I, c i = c j → w i = w j → i = j) :
    (∑ i ∈ I, ‖row 0 (c i) (w i)‖ ^ 4) ≤
      ∑ t ∈ V, ∑ m ∈ M, ∑ z ∈ U m, ‖row t m z‖ ^ 4 := by
  classical
  let p : ι → Σ _ : α, α := fun i => ⟨c i, w i⟩
  have hp : Set.InjOn p I := by
    intro i h₁ j h₂ h
    exact hi i h₁ j h₂ (congrArg Sigma.fst h) (congrArg (fun a : Σ _ : α, α => a.2) h)
  have hsub : I.image p ⊆ M.sigma U := by
    intro a ha
    obtain ⟨i, h, rfl⟩ := mem_image.mp ha
    exact mem_sigma.mpr ⟨hc i h, hw i h⟩
  calc
    _ = ∑ a ∈ I.image p, ‖row 0 a.1 a.2‖ ^ 4 := (sum_image hp).symm
    _ ≤ ∑ a ∈ M.sigma U, ‖row 0 a.1 a.2‖ ^ 4 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ m ∈ M, ∑ z ∈ U m, ‖row 0 m z‖ ^ 4 := by rw [sum_sigma]
    _ ≤ _ := single_le_sum (f := fun t => ∑ m ∈ M, ∑ z ∈ U m, ‖row t m z‖ ^ 4)
      (fun _ _ => by positivity) hV

theorem weight_mul (a H r n : ℝ) (hn : 0 ≤ n) :
    weight (a*n) (H*n) (r*n) = n * weight a H r := by
  unfold weight
  rw [mul_min_of_nonneg _ _ hn, mul_min_of_nonneg _ _ hn, mul_max_of_nonneg _ _ hn]
  ring_nf

set_option maxHeartbeats 800000 in
theorem normalized_fourth {ι α : Type*} [Zero α] (I : Finset ι)
    (V M : Finset α) (U : α → Finset α) (row : α → α → α → ℂ)
    (c w : ι → α) (hV : 0 ∈ V)
    (hc : ∀ i ∈ I, c i ∈ M) (hw : ∀ i ∈ I, w i ∈ U (c i))
    (hi : ∀ i ∈ I, ∀ j ∈ I, c i = c j → w i = w j → i = j)
    (f : ι → ℂ) (hf : ∀ i ∈ I, ‖f i‖ ≤ 1)
    {q u v s l a e ε : ℝ} {n A H r : ℕ} (hq : 1 ≤ q)
    (ha : (A : ℝ) = a*n) (hH : (H : ℝ) = (1-u-v+s+l)*n)
    (hr : (r : ℝ) = (1-u+l)*n)
    (hs : 0 ≤ s) (hl : 0 ≤ l) (huse : usable u v a e)
    (hsize : (I.card : ℝ) ≤ q ^ (((1-u)+(1-v)-a)*n))
    (hmom : (∑ t ∈ V, ∑ m ∈ M, ∑ z ∈ U m, ‖row t m z‖ ^ 4) /
      q ^ (4*(A+H)+r+0) ≤ q ^ (ε*n-weight A H r)) :
    (‖∑ i ∈ I, f i * row 0 (c i) (w i)‖ / q^(n+H)) ^ 4 ≤ q ^ ((ε-e)*n) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hrow := (fourth_sample I V M U row c w hV hc hw hi).trans
    ((div_le_iff₀ (by positivity)).mp hmom)
  have hnorm := (fourth_weighted I f (fun i => row 0 (c i) (w i)) hf).trans
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hsize 3) hrow
      (by positivity) (by positivity))
  rw [div_pow]
  apply le_trans (div_le_div_of_nonneg_right hnorm (by positivity))
  rw [← Real.rpow_mul_natCast hq0.le, ← Real.rpow_natCast q (4*(A+H)+r+0),
    ← Real.rpow_natCast q (n+H), ← Real.rpow_mul_natCast hq0.le,
    ← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_sub hq0]
  apply Real.rpow_le_rpow_of_exponent_le hq
  push_cast
  rw [ha, hH, hr, weight_mul _ _ _ _ (Nat.cast_nonneg _)]
  have hg := mul_le_mul_of_nonneg_left (huse.2.2.2.2 s l hs hl) (Nat.cast_nonneg n)
  unfold gap at hg
  linarith only [hg]

end AffineHighCorner
end

section
namespace AffineHighRatio

open Finset Polynomial OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open scoped Classical

variable {F : Type*} [Field F] {A B L s u v x y : F[X]}

private theorem phase_mod (ψ : AddChar F ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0)
    (p r : F[X]) (hp : Pair A B L s u v x y) :
    e ψ (s*L) (-(p*(x % (s*L)) + r*(y % (s*L)))) =
      e ψ (s*L*A*B) (-(p*B^2+r*A^2)) *
      (e ψ (L*A) (p*u) * e ψ (L*B) (-r*v)) := by
  have hred : e ψ (s*L) (-(p*(x % (s*L)) + r*(y % (s*L)))) =
      e ψ (s*L) (-(p*x+r*y)) := by
    apply e_congr ψ (mul_ne_zero hs hL)
    refine ⟨p*(x/(s*L))+r*(y/(s*L)), ?_⟩
    linear_combination -p * EuclideanDomain.div_add_mod x (s*L) -
      r * EuclideanDomain.div_add_mod y (s*L)
  rw [hred, ← e_scale ψ (mul_ne_zero hs hL) (mul_ne_zero hA hB), ← e_scale ψ (mul_ne_zero hL hA) (mul_ne_zero hs hB),
    ← e_scale ψ (mul_ne_zero hL hB) (mul_ne_zero hs hA),
    show s*L*(A*B) = s*L*A*B by ring, show L*A*(s*B) = s*L*A*B by ring,
    show L*B*(s*A) = s*L*A*B by ring, ← e_add, ← e_add]
  congr 1
  linear_combination -p*B * hp.1 - r*A * hp.2.1

theorem shift_poly :
    Shift A B L s u v ↔ IsCoprime u (L*A) ∧ IsCoprime v (L*B) ∧
      L*A*B ∣ s - B*polyModInv (L*A) u + A*polyModInv (L*B) v := by
  constructor
  · rintro ⟨i,j,hi,hj,ht⟩
    have hu : IsCoprime u (L*A) := by
      obtain ⟨b,hb⟩ := hi
      exact ⟨i,-b,by linear_combination hb⟩
    have hv : IsCoprime v (L*B) := by
      obtain ⟨c,hc⟩ := hj
      exact ⟨j,-c,by linear_combination hc⟩
    obtain ⟨b,hb⟩ := dvd_sub_polyModInv_of_mul_sub_one hu (mul_comm i u ▸ hi : L*A ∣ u*i-1)
    obtain ⟨c,hc⟩ := dvd_sub_polyModInv_of_mul_sub_one hv (mul_comm j v ▸ hj : L*B ∣ v*j-1)
    obtain ⟨t,ht⟩ := ht
    exact ⟨hu,hv,b-c-t,by linear_combination B * hb - A * hc - ht⟩
  · rintro ⟨hu,hv,t,ht⟩
    exact ⟨polyModInv (L*A) u, polyModInv (L*B) v,
      by rw [mul_comm (polyModInv _ _) u]; exact dvd_mul_polyModInv_sub_one hu,
      by rw [mul_comm (polyModInv _ _) v]; exact dvd_mul_polyModInv_sub_one hv,
      -t, by linear_combination -ht⟩

variable [Fintype F]

noncomputable def unitReps (M : F[X]) : Finset F[X] :=
  (residues M).filter fun x => IsCoprime x M

private theorem inverse_pairs_as_filter (A B L s : F[X]) :
    inversePairs A B L s = (unitReps (L*A) ×ˢ unitReps (L*B)).filter
      fun z => L*A*B ∣ s - B*polyModInv (L*A) z.1 + A*polyModInv (L*B) z.2 := by
  ext z
  simp only [inversePairs, unitReps, mem_filter, mem_product, shift_poly]
  tauto

theorem kl_sum (ψ : AddChar F ℂ) {M : F[X]} (hm : M ≠ 0) (p b : F[X]) :
    kl ψ M p b = ∑ u ∈ unitReps M,
      e ψ M (p*u+b*polyModInv M u) := by
  rw [kl, polyKloostermanSum, unitReps, residues, natDegree_normalize, sum_filter, sum_filter]
  rw [sum_image (show Set.InjOn (fun u : OddTwin.V F M.natDegree => u.val)
    (univ : Finset (OddTwin.V F M.natDegree)) from fun _ _ _ _ h => Subtype.ext h)]
  refine sum_congr rfl fun u _ => ?_
  simp only [coprime_norm hm]
  split
  · rename_i hu
    rw [mul_assoc (leadUnit M) p, mul_assoc (leadUnit M) b, ← mul_add]
    apply e_congr ψ hm
    rw [add_sub_add_left_eq_sub, ← mul_sub]
    exact dvd_mul_of_dvd_right (modInv_norm hm hu) b
  · rfl

omit [Fintype F] in
private theorem factor_row (ψ : AddChar F ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0)
    (p r b : F[X]) :
    e ψ (L*A*B) (b*(s-B*polyModInv (L*A) u+A*polyModInv (L*B) v)) *
      (e ψ (L*A) (p*u) * e ψ (L*B) (-r*v)) =
    e ψ (L*A*B) (b*s) *
      (e ψ (L*A) (p*u + -b*polyModInv (L*A) u) *
        e ψ (L*B) (-r*v + b*polyModInv (L*B) v)) := by
  rw [← e_scale ψ (mul_ne_zero hL hA) hB, ← e_scale ψ (mul_ne_zero hL hB) hA,
    ← e_scale ψ (mul_ne_zero hL hA) hB (p*u + -b*polyModInv (L*A) u),
    ← e_scale ψ (mul_ne_zero hL hB) hA (-r*v + b*polyModInv (L*B) v),
    show L*B*A = L*A*B by ring]
  simp only [← e_add]
  congr 1
  ring

set_option maxHeartbeats 1200000 in
theorem inverse_fourier (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (p r s : F[X]) :
    (Fintype.card F : ℂ) ^ (L*A*B).natDegree *
      (∑ z ∈ inversePairs A B L s,
        e ψ (L*A) (p*z.1) * e ψ (L*B) (-r*z.2)) =
      ∑ b : V F (L*A*B).natDegree, e ψ (L*A*B) (b.val*s) *
        (kl ψ (L*A) p (-b.val) * kl ψ (L*B) (-r) b.val) := by
  have hm := mul_ne_zero (mul_ne_zero hL hA) hB
  rw [inverse_pairs_as_filter, sum_filter, mul_sum]
  conv_rhs =>
    arg 2
    ext b
    rw [kl_sum ψ (mul_ne_zero hL hA), kl_sum ψ (mul_ne_zero hL hB), sum_mul_sum]
    simp only [mul_sum]
    rw [← sum_product']
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro z _
  simp only [← factor_row ψ hA hB hL, ← sum_mul, e_orthogonal ψ hψ hm]
  split <;> simp

theorem ratio_identity (ψ : AddChar F ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0)
    (hab : IsCoprime A B) (p r : F[X]) :
    (∑ z ∈ ratioPairs A B L s, e ψ (s*L) (-(p*z.1+r*z.2))) =
    e ψ (s*L*A*B) (-(p*B^2+r*A^2)) *
      ∑ z ∈ inversePairs A B L s, e ψ (L*A) (p*z.1) * e ψ (L*B) (-r*z.2) := by
  rw [mul_sum]
  symm
  exact sum_inverse_eq_sum_ratio hs hA hB hL hab
    (fun u v => e ψ (s*L*A*B) (-(p*B^2+r*A^2)) *
      (e ψ (L*A) (p*u) * e ψ (L*B) (-r*v)))
    (fun x y => e ψ (s*L) (-(p*x+r*y)))
    (fun _ _ _ _ h _ => (phase_mod ψ hA hB hL hs p r h).symm)

theorem inverse_identity (ψ : AddChar F ℂ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0)
    (hab : IsCoprime A B) (p r : F[X]) :
    (∑ z ∈ inversePairs A B L s, e ψ (L*A) (p*z.1) * e ψ (L*B) (-r*z.2)) =
    e ψ (s*L*A*B) (p*B^2+r*A^2) *
      ∑ z ∈ ratioPairs A B L s, e ψ (s*L) (-(p*z.1+r*z.2)) := by
  rw [ratio_identity ψ hA hB hL hs hab, ← mul_assoc, ← e_add, add_neg_cancel]
  simp [e, OddTwin.Char3ReflectionEngine.residueChar_zero]

set_option maxHeartbeats 1200000 in
theorem ratio_fourier (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0)
    (hab : IsCoprime A B) (p r : F[X]) :
    (Fintype.card F : ℂ) ^ (L*A*B).natDegree *
      (∑ z ∈ ratioPairs A B L s, e ψ (s*L) (-(p*z.1+r*z.2))) =
    e ψ (s*L*A*B) (-(p*B^2+r*A^2)) *
      ∑ b : V F (L*A*B).natDegree, e ψ (L*A*B) (b.val*s) *
        (kl ψ (L*A) p (-b.val) * kl ψ (L*B) (-r) b.val) := by
  rw [ratio_identity ψ hA hB hL hs hab, mul_left_comm, inverse_fourier ψ hψ hA hB hL]

end AffineHighRatio
end

section
namespace AffineHighRatio

open Polynomial Finset OddTwin.Char3Prop26Closure
open scoped Classical

variable {F : Type*} [Field F] {A B L s h M x y : F[X]}

noncomputable def dual (h M x : F[X]) := polyModInv M (h*x) % M

theorem dual_dvd (hh : IsCoprime h M) (hx : IsCoprime x M) :
    M ∣ h*x*dual h M x - 1 := by
  have hsub := dvd_mul_of_dvd_right (residue_dvd M (polyModInv M (h*x))) (h*x)
  rw [dual]
  convert dvd_sub (dvd_mul_polyModInv_sub_one (hh.mul_left hx)) hsub using 1
  ring

private theorem dual_coprime (hh : IsCoprime h M) (hx : IsCoprime x M) :
    IsCoprime (dual h M x) M := by
  obtain ⟨t,ht⟩ := dual_dvd hh hx
  exact ⟨h*x, -t, by linear_combination ht⟩

theorem dual_inv (hh : IsCoprime h M) (hx : IsCoprime x M) :
    M ∣ h * dual h M x - polyModInv M x := by
  apply dvd_sub_polyModInv_of_mul_sub_one hx
  rw [← mul_assoc, mul_comm x h]
  exact dual_dvd hh hx

variable [Fintype F]

private theorem dual_mem (hm : M ≠ 0) (hh : IsCoprime h M) (hx : x ∈ unitReps M) :
    dual h M x ∈ unitReps M :=
  mem_filter.mpr ⟨residue_mem hm _, dual_coprime hh (mem_filter.mp hx).2⟩

private theorem dual_twice (hm : M ≠ 0) (hh : IsCoprime h M) (hx : x ∈ unitReps M) :
    dual h M (dual h M x) = x := by
  have hd := dual_mem hm hh hx
  have hu := hh.mul_left (mem_filter.mp hd).2
  apply residue_ext hm (mem_filter.mp (dual_mem hm hh hd)).1 (mem_filter.mp hx).1
  apply hu.symm.dvd_of_dvd_mul_left
  obtain ⟨t,ht⟩ := dual_dvd hh (mem_filter.mp hd).2
  obtain ⟨u,hu'⟩ := dual_dvd hh (mem_filter.mp hx).2
  exact ⟨t-u, by linear_combination ht - hu'⟩

noncomputable def originalPairs (A B L s h : F[X]) : Finset (F[X] × F[X]) :=
  ((unitReps (L*A)) ×ˢ (unitReps (L*B))).filter
    fun z => L*A*B ∣ h*(B*z.1-A*z.2)-s

private theorem dual_shift (hhA : IsCoprime h (L*A)) (hhB : IsCoprime h (L*B))
    (hx : x ∈ unitReps (L*A)) (hy : y ∈ unitReps (L*B)) :
    Shift A B L s (dual h (L*A) x) (dual h (L*B) y) ↔ L*A*B ∣ h*(B*x-A*y)-s := by
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  have hx'' := dual_coprime hhA hx'
  have hy'' := dual_coprime hhB hy'
  constructor
  · intro ht
    have he₁ := dvd_sub_polyModInv_of_mul_sub_one hx''
      (show L*A ∣ dual h (L*A) x * (h*x) - 1 by
        rw [mul_comm (dual _ _ _)]; exact dual_dvd hhA hx')
    have he₂ := dvd_sub_polyModInv_of_mul_sub_one hy''
      (show L*B ∣ dual h (L*B) y * (h*y) - 1 by
        rw [mul_comm (dual _ _ _)]; exact dual_dvd hhB hy')
    obtain ⟨u,hu⟩ := he₁
    obtain ⟨v,hv⟩ := he₂
    obtain ⟨t,ht⟩ := (shift_poly.mp ht).2.2
    exact ⟨u-v-t, by linear_combination B * hu - A * hv - ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨h*x, h*y, dual_dvd hhA hx', dual_dvd hhB hy', t, by linear_combination ht⟩

set_option maxHeartbeats 1200000 in
theorem original_inverse (ψ : AddChar F ℂ) (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0)
    (hhA : IsCoprime h (L*A)) (hhB : IsCoprime h (L*B)) (s : F[X]) :
    (∑ z ∈ originalPairs A B L s h,
      e ψ (L*A) (polyModInv (L*A) z.1) * e ψ (L*B) (-polyModInv (L*B) z.2)) =
    ∑ z ∈ inversePairs A B L s, e ψ (L*A) (h*z.1) * e ψ (L*B) (-h*z.2) := by
  have hma := mul_ne_zero hL hA
  have hmb := mul_ne_zero hL hB
  let f := fun z : F[X] × F[X] => (dual h (L*A) z.1, dual h (L*B) z.2)
  have flip (z : F[X] × F[X]) (hx : z.1 ∈ unitReps (L*A)) (hy : z.2 ∈ unitReps (L*B)) :
      f (f z) = z := Prod.ext (dual_twice hma hhA hx) (dual_twice hmb hhB hy)
  refine sum_bij (fun z _ => f z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hxy,ht⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (dual_mem hma hhA hx)).1,
      (mem_filter.mp (dual_mem hmb hhB hy)).1⟩, (dual_shift hhA hhB hx hy).mpr ht⟩
  · intro a ha b hb he
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_filter.mp ha).1
    obtain ⟨h₃,h₄⟩ := mem_product.mp (mem_filter.mp hb).1
    exact (flip a h₁ h₂).symm.trans ((congrArg f he).trans (flip b h₃ h₄))
  · intro z hz
    obtain ⟨hxy,ht⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hu,hv,_⟩ := shift_poly.mp ht
    have hx' : z.1 ∈ unitReps (L*A) := mem_filter.mpr ⟨hx,hu⟩
    have hy' : z.2 ∈ unitReps (L*B) := mem_filter.mpr ⟨hy,hv⟩
    have h₁ := dual_mem hma hhA hx'
    have h₂ := dual_mem hmb hhB hy'
    refine ⟨f z, mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩, ?_⟩, flip z hx' hy'⟩
    apply (dual_shift hhA hhB h₁ h₂).mp
    rwa [dual_twice hma hhA hx', dual_twice hmb hhB hy']
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    symm
    refine congrArg₂ (· * ·) (e_congr ψ hma (dual_inv hhA (mem_filter.mp hx).2)) ?_
    apply e_congr ψ hmb
    obtain ⟨t,ht⟩ := dual_inv hhB (mem_filter.mp hy).2
    exact ⟨-t, by dsimp only [f]; linear_combination -ht⟩

noncomputable def ratioSet (A B L s : F[X]) : Finset F[X] :=
  (unitReps (s*L)).filter fun x => s ∣ B-A*x ∧ IsCoprime ((B-A*x)/s) L

private theorem ratio_mem (hs : s ≠ 0) (hp : (x,y) ∈ ratioPairs A B L s) :
    x ∈ ratioSet A B L s := by
  obtain ⟨hxy,⟨t,ht⟩,u,hu,hcop⟩ := mem_filter.mp hp
  have hx : IsCoprime x (s*L) := ⟨y,-t,by dsimp at ht; linear_combination ht⟩
  have he : B-A*x = s*u := by dsimp at hu; linear_combination -hu
  have hdiv : (B-A*x)/s = u := by
    apply mul_left_cancel₀ hs
    rw [EuclideanDomain.mul_div_cancel' hs (show s ∣ B-A*x from ⟨u, he⟩), he]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hxy).1,hx⟩, ⟨u, he⟩,
    by rw [hdiv]; exact hcop⟩

theorem ratio_single (ψ : AddChar F ℂ) (hs : s ≠ 0) (hL : L ≠ 0) (A B h : F[X]) :
    (∑ z ∈ ratioPairs A B L s, e ψ (s*L) (-(h*z.1+h*z.2))) =
      ∑ x ∈ ratioSet A B L s, e ψ (s*L) (-h*(x + polyModInv (s*L) x)) := by
  have hm := mul_ne_zero hs hL
  have hinv (x y : F[X]) (hp : (x,y) ∈ ratioPairs A B L s) :
      s*L ∣ y - polyModInv (s*L) x :=
    dvd_sub_polyModInv_of_mul_sub_one (mem_filter.mp (mem_filter.mp (ratio_mem hs hp)).1).2
      (mem_filter.mp hp).2.1
  refine sum_bij (fun z _ => z.1) (fun z hz => ratio_mem hs hz) ?_ ?_ ?_
  · rintro ⟨x,y⟩ hz ⟨w,v⟩ hw he
    change x = w at he
    subst w
    refine Prod.ext rfl (residue_ext hm (mem_product.mp (mem_filter.mp hz).1).2
      (mem_product.mp (mem_filter.mp hw).1).2 ?_)
    simpa using dvd_sub (hinv x y hz) (hinv x v hw)
  · intro x hx
    obtain ⟨hu,hd,hc⟩ := mem_filter.mp hx
    obtain ⟨hmx,hcop⟩ := mem_filter.mp hu
    have hrat : Ratio A B L s x (polyModInv (s*L) x) := by
      refine ⟨dvd_mul_polyModInv_sub_one hcop, (B-A*x)/s, ?_, hc⟩
      rw [EuclideanDomain.mul_div_cancel' hs hd]
      ring
    exact ⟨(x, polyModInv (s*L) x % (s*L)),
      mem_filter.mpr ⟨mem_product.mpr ⟨hmx,residue_mem hm _⟩,
        hrat.move (by simp) (residue_dvd _ _)⟩, rfl⟩
  · rintro ⟨x,y⟩ hz
    apply e_congr ψ hm
    obtain ⟨t,ht⟩ := hinv x y hz
    exact ⟨-h*t, by dsimp only; linear_combination -h * ht⟩

theorem first_completion (ψ : AddChar F ℂ) (hA : A ≠ 0) (hB : B ≠ 0)
    (hL : L ≠ 0) (hs : s ≠ 0) (hab : IsCoprime A B)
    (hhA : IsCoprime h (L*A)) (hhB : IsCoprime h (L*B)) :
    (∑ z ∈ originalPairs A B L s h,
      e ψ (L*A) (polyModInv (L*A) z.1) * e ψ (L*B) (-polyModInv (L*B) z.2)) =
    e ψ (s*L*A*B) (h*B^2+h*A^2) *
      ∑ x ∈ ratioSet A B L s, e ψ (s*L) (-h*(x + polyModInv (s*L) x)) := by
  rw [original_inverse ψ hA hB hL hhA hhB, inverse_identity ψ hA hB hL hs hab, ratio_single ψ hs hL]

theorem second_completion (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (hA : A ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hs : s ≠ 0)
    (hab : IsCoprime A B) (h : F[X]) :
    (Fintype.card F : ℂ) ^ (L*A*B).natDegree *
      (∑ x ∈ ratioSet A B L s, e ψ (s*L) (-h*(x + polyModInv (s*L) x))) =
    e ψ (s*L*A*B) (-(h*B^2+h*A^2)) *
      ∑ b : OddTwin.V F (L*A*B).natDegree, e ψ (L*A*B) (b.val*s) *
        (kl ψ (L*A) h (-b.val) * kl ψ (L*B) (-h) b.val) := by
  rw [← ratio_single ψ hs hL, ratio_fourier ψ hψ hA hB hL hs hab]

end AffineHighRatio
end
