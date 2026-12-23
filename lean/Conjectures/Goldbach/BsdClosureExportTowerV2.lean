import Mathlib
import Conjectures.Bsd.ClosureSeedEc01b

noncomputable section

open scoped Quaternion

private theorem aux_mul_assoc_quat (a b c : ℍ) : a * b * c = a * (b * c) := mul_assoc a b c
private theorem aux_mul_add_quat (a b c : ℍ) : a * (b + c) = a * b + a * c := mul_add a b c
private theorem aux_add_mul_quat (a b c : ℍ) : (a + b) * c = a * c + b * c := add_mul a b c

namespace Conjectures.Bsd.SeedEcTower

abbrev Curve := Conjectures.Bsd.SeedEC.Curve

/-- Standard algebraic closure of Q (KB in source; QB of RankCircuits.XL.North). -/
abbrev KB : Type := AlgebraicClosure ℚ
instance : Field KB := inferInstanceAs (Field (AlgebraicClosure ℚ))
instance : CharZero KB := inferInstanceAs (CharZero (AlgebraicClosure ℚ))
instance : IsAlgClosed KB := inferInstanceAs (IsAlgClosed (AlgebraicClosure ℚ))

end Conjectures.Bsd.SeedEcTower


/-! ### /ST/QScalar.lean (transcribed from source) -/

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower

open scoped RealInnerProductSpace

instance : CharZero ℍ := ⟨fun _ _ h => Nat.cast_injective (R := ℝ)
  (congrArg (fun q : ℍ => q.re) h)⟩

def qi : ℍ := ⟨0, 1, 0, 0⟩
def qj : ℍ := ⟨0, 0, 1, 0⟩
def qk : ℍ := ⟨0, 0, 0, 1⟩

@[simp] lemma qi_re : qi.re = 0 := rfl
@[simp] lemma qi_imI : qi.imI = 1 := rfl
@[simp] lemma qi_imJ : qi.imJ = 0 := rfl
@[simp] lemma qi_imK : qi.imK = 0 := rfl
@[simp] lemma qj_re : qj.re = 0 := rfl
@[simp] lemma qj_imI : qj.imI = 0 := rfl
@[simp] lemma qj_imJ : qj.imJ = 1 := rfl
@[simp] lemma qj_imK : qj.imK = 0 := rfl
@[simp] lemma qk_re : qk.re = 0 := rfl
@[simp] lemma qk_imI : qk.imI = 0 := rfl
@[simp] lemma qk_imJ : qk.imJ = 0 := rfl
@[simp] lemma qk_imK : qk.imK = 1 := rfl

@[simp] lemma qi_mul_qi : qi * qi = -1 := by ext <;> simp
@[simp] lemma qi_mul_qj : qi * qj = qk := by ext <;> simp
@[simp] lemma qi_mul_qk : qi * qk = -qj := by ext <;> simp
@[simp] lemma qj_mul_qi : qj * qi = -qk := by ext <;> simp
@[simp] lemma qj_mul_qj : qj * qj = -1 := by ext <;> simp
@[simp] lemma qj_mul_qk : qj * qk = qi := by ext <;> simp
@[simp] lemma qk_mul_qi : qk * qi = qj := by ext <;> simp
@[simp] lemma qk_mul_qj : qk * qj = -qi := by ext <;> simp
@[simp] lemma qk_mul_qk : qk * qk = -1 := by ext <;> simp

@[simp] lemma star_qi : star qi = -qi := Quaternion.star_eq_neg.mpr rfl
@[simp] lemma normSq_qi : Quaternion.normSq qi = 1 := by simp [Quaternion.normSq_def]
@[simp] lemma norm_qi : ‖qi‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self]; simp
@[simp] lemma inv_qi : qi⁻¹ = -qi := by simp [Quaternion.inv_def]

@[simp] lemma star_qj : star qj = -qj := Quaternion.star_eq_neg.mpr rfl
@[simp] lemma normSq_qj : Quaternion.normSq qj = 1 := by simp [Quaternion.normSq_def]
@[simp] lemma norm_qj : ‖qj‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self]; simp
@[simp] lemma inv_qj : qj⁻¹ = -qj := by simp [Quaternion.inv_def]

@[simp] lemma star_qk : star qk = -qk := Quaternion.star_eq_neg.mpr rfl
@[simp] lemma normSq_qk : Quaternion.normSq qk = 1 := by simp [Quaternion.normSq_def]
@[simp] lemma norm_qk : ‖qk‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self]; simp
@[simp] lemma inv_qk : qk⁻¹ = -qk := by simp [Quaternion.inv_def]

/-- Standard orthonormal basis (1, i, j, k). -/
def qb : OrthonormalBasis (Fin 4) ℝ ℍ :=
  .ofRepr Quaternion.linearIsometryEquivTuple

@[simp] lemma qb_zero : qb 0 = 1 := by rw [qb, OrthonormalBasis.coe_ofRepr]; rfl
@[simp] lemma qb_one : qb 1 = qi := by rw [qb, OrthonormalBasis.coe_ofRepr]; rfl
@[simp] lemma qb_two : qb 2 = qj := by rw [qb, OrthonormalBasis.coe_ofRepr]; rfl
@[simp] lemma qb_three : qb 3 = qk := by rw [qb, OrthonormalBasis.coe_ofRepr]; rfl

lemma re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by
  simp [mul_comm]

lemma real_inner_quat_def' (p q : ℍ) : ⟪p, q⟫ = (star p * q).re :=
  (real_inner_comm q p).trans (re_mul_comm q (star p))

lemma qRe_inner (p : ℍ) : ⟪p, (1 : ℍ)⟫ = p.re := by simp [Quaternion.inner_def]

lemma qRe_le (p : ℍ) : |p.re| ≤ ‖p‖ := by
  simpa [qRe_inner] using abs_real_inner_le_norm p 1

@[simp] lemma coeComplex_neg (z : ℂ) : ((-z : ℂ) : ℍ) = -(z : ℍ) :=
  map_neg Quaternion.ofComplex _

@[simp] lemma coeComplex_star (z : ℂ) :
    ((starRingEnd ℂ z : ℂ) : ℍ) = star (z : ℍ) := by ext <;> simp

@[simp] lemma normSq_coeComplex (z : ℂ) :
    Quaternion.normSq (z : ℍ) = Complex.normSq z := by
  simp [Quaternion.normSq_def, Complex.normSq_apply]

@[simp] lemma norm_coeComplex (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, normSq_coeComplex,
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma continuous_coeComplex : Continuous Quaternion.coeComplex :=
  Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional

@[simp] lemma coeComplex_sub (z w : ℂ) :
    ((z - w : ℂ) : ℍ) = (z : ℍ) - (w : ℍ) := map_sub Quaternion.ofComplex _ _

@[simp] lemma coeComplex_inv (z : ℂ) : ((z⁻¹ : ℂ) : ℍ) = (z : ℍ)⁻¹ :=
  map_inv₀ Quaternion.ofComplex _

@[simp] lemma coeComplex_div (z w : ℂ) :
    ((z / w : ℂ) : ℍ) = (z : ℍ) / (w : ℍ) := map_div₀ Quaternion.ofComplex _ _

lemma coeComplex_I : (Complex.I : ℍ) = qi := rfl

lemma qi_mul_complex (z : ℂ) : qi * (z : ℍ) = (z : ℍ) * qi := by ext <;> simp

lemma qj_mul_complex (z : ℂ) : qj * (z : ℍ) = star (z : ℍ) * qj := by ext <;> simp

@[simp] lemma qcoe_ratCast (x : ℚ) : ((x : ℝ) : ℍ) = (x : ℍ) :=
  map_ratCast (algebraMap ℝ ℍ) _

@[simp] lemma qre_ratCast (x : ℚ) : (x : ℍ).re = (x : ℝ) :=
  congrArg (fun q : ℍ => q.re) (qcoe_ratCast x).symm

@[simp] lemma qimI_ratCast (x : ℚ) : (x : ℍ).imI = 0 :=
  congrArg (fun q : ℍ => q.imI) (qcoe_ratCast x).symm

@[simp] lemma qimJ_ratCast (x : ℚ) : (x : ℍ).imJ = 0 :=
  congrArg (fun q : ℍ => q.imJ) (qcoe_ratCast x).symm

@[simp] lemma qimK_ratCast (x : ℚ) : (x : ℍ).imK = 0 :=
  congrArg (fun q : ℍ => q.imK) (qcoe_ratCast x).symm

lemma re_conj {u : ℍ} (hu : u ≠ 0) (x : ℍ) : (u * x * u⁻¹).re = x.re := by
  rw [re_mul_comm, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

lemma qi_mul_comm_iff (x : ℍ) : qi * x = x * qi ↔ x.imJ = 0 ∧ x.imK = 0 := by
  constructor
  · intro h
    have h₁ := congrArg (fun q : ℍ => q.imJ) h
    have h₂ := congrArg (fun q : ℍ => q.imK) h
    simp at h₁ h₂
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    ext <;> simp [h₁, h₂]

lemma qi_mul_anticomm_iff (x : ℍ) : qi * x = -(x * qi) ↔ x.re = 0 ∧ x.imI = 0 := by
  constructor
  · intro h
    have h₁ := congrArg (fun q : ℍ => q.re) h
    have h₂ := congrArg (fun q : ℍ => q.imI) h
    simp at h₁ h₂
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    ext <;> simp [h₁, h₂]

end Conjectures.Bsd.SeedEcTower

/-! ### /ST/QField.lean (transcribed from source) -/

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower

structure QField extends Subfield ℍ where
  star_mem' : ∀ {q}, q ∈ carrier → star q ∈ carrier

namespace QField

instance : SetLike QField ℍ where
  coe K := K.carrier
  coe_injective := by
    rintro ⟨F, h⟩ ⟨G, k⟩ he
    have : F = G := SetLike.ext' he
    cases this; rfl

instance : PartialOrder QField where
  le F G := ∀ ⦃x⦄, x ∈ F → x ∈ G
  le_refl _ := fun _ h => h
  le_trans _ _ _ h1 h2 := fun _ hx => h2 (h1 hx)
  le_antisymm F G h1 h2 := SetLike.ext fun x => ⟨fun hx => h1 hx, fun hx => h2 hx⟩

instance : SubfieldClass QField ℍ :=
  { add_mem := fun {S} => S.add_mem'
    one_mem := fun S => S.one_mem'
    zero_mem := fun S => S.zero_mem'
    neg_mem := fun {S} => S.neg_mem'
    mul_mem := fun {S} => S.mul_mem'
    inv_mem := fun {S} {x} (hx : x ∈ S) => S.inv_mem' x hx }

instance : StarMemClass QField ℍ where
  star_mem := @star_mem'

lemma ext {F G : QField} (h : ∀ q, q ∈ F ↔ q ∈ G) : F = G := SetLike.ext h

instance : OrderTop QField where
  top := ⟨⊤, fun _ => trivial⟩
  le_top _ := fun _ _ => trivial

@[simp] lemma mem_top (x : ℍ) : x ∈ (⊤ : QField) := trivial

instance : SemilatticeInf QField where
  inf F G := ⟨F.toSubfield ⊓ G.toSubfield, fun h => ⟨F.star_mem' h.1, G.star_mem' h.2⟩⟩
  inf_le_left _ _ := fun _ h => h.1
  inf_le_right _ _ := fun _ h => h.2
  le_inf _ _ _ h k := fun _ he => ⟨h he, k he⟩

end QField

def qReal : QField where
  toSubfield := (algebraMap ℝ ℍ).fieldRange
  star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x, (Quaternion.star_coe _).symm⟩

def qComplex : QField where
  toSubfield := Quaternion.ofComplex.toRingHom.fieldRange
  star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨_, coeComplex_star x⟩

def qRat : QField where
  toSubfield := (Rat.castHom ℍ).fieldRange
  star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x, (star_ratCast _).symm⟩

lemma mem_qReal {x : ℍ} : x ∈ qReal ↔ ∃ y : ℝ, ↑y = x := Iff.rfl
lemma mem_qComplex {x : ℍ} : x ∈ qComplex ↔ ∃ y : ℂ, ↑y = x := Iff.rfl
lemma mem_qRat {x : ℍ} : x ∈ qRat ↔ ∃ y : ℚ, ↑y = x := Iff.rfl

lemma qReal_le_qComplex : qReal ≤ qComplex := by
  rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩

lemma qRat_le (F : QField) : qRat ≤ F := by
  rintro _ ⟨x, rfl⟩; exact SubfieldClass.ratCast_mem _ _

@[simp] lemma coe_mem_qReal (x : ℝ) : (x : ℍ) ∈ qReal := ⟨_, rfl⟩
@[simp] lemma coe_mem_qComplex (x : ℝ) : (x : ℍ) ∈ qComplex := qReal_le_qComplex (coe_mem_qReal _)
@[simp] lemma coeComplex_mem_qComplex (x : ℂ) : (x : ℍ) ∈ qComplex := ⟨_, rfl⟩

lemma mem_qReal_iff {x : ℍ} :
    x ∈ qReal ↔ x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0 := by
  rw [mem_qReal]
  refine ⟨?_, fun h => ⟨x.re, ?_⟩⟩
  · rintro ⟨_, rfl⟩; simp
  · ext <;> simp [h]

lemma mem_qReal_iff_star {x : ℍ} : x ∈ qReal ↔ star x = x :=
  Quaternion.eq_re_iff_mem_range_coe.symm.trans Quaternion.star_eq_self.symm

lemma mem_qComplex_iff {x : ℍ} : x ∈ qComplex ↔ x.imJ = 0 ∧ x.imK = 0 := by
  rw [mem_qComplex]
  refine ⟨?_, fun h => ⟨⟨x.re, x.imI⟩, ?_⟩⟩
  · rintro ⟨_, rfl⟩; simp
  · ext <;> simp [h]

lemma mem_qComplex_iff_comm {x : ℍ} : x ∈ qComplex ↔ qi * x = x * qi := by
  rw [mem_qComplex_iff, qi_mul_comm_iff]

@[simp] lemma qi_mem_qComplex : qi ∈ qComplex := mem_qComplex_iff_comm.mpr rfl

lemma commute_of_mem_qReal {x : ℍ} (hx : x ∈ qReal) (y : ℍ) : Commute x y := by
  obtain ⟨_, rfl⟩ := mem_qReal.mp hx
  exact Quaternion.coe_commute _ _

lemma commute_of_mem_qComplex {x y : ℍ} (hx : x ∈ qComplex) (hy : y ∈ qComplex) :
    Commute x y := by
  obtain ⟨_, rfl⟩ := mem_qComplex.mp hx
  obtain ⟨_, rfl⟩ := mem_qComplex.mp hy
  exact (Commute.all _ _).map Quaternion.ofComplex

namespace QField

/-- Field of quaternions with coefficients in `s`. -/
def ofRat (s : Subfield ℝ) : QField :=
  { carrier := {x | x.re ∈ s ∧ x.imI ∈ s ∧ x.imJ ∈ s ∧ x.imK ∈ s}, add_mem' := by
      rintro x y ⟨xr, xi, xj, xk⟩ ⟨yr, yi, yj, yk⟩
      exact ⟨add_mem xr yr, add_mem xi yi, add_mem xj yj, add_mem xk yk⟩
    one_mem' := by simp
    zero_mem' := by simp
    neg_mem' := by
      rintro x ⟨xr, xi, xj, xk⟩
      exact ⟨neg_mem xr, neg_mem xi, neg_mem xj, neg_mem xk⟩
    mul_mem' := by
      rintro x y ⟨xr, xi, xj, xk⟩ ⟨yr, yi, yj, yk⟩
      simp only [Set.mem_ofPred_eq, Quaternion.re_mul, Quaternion.imI_mul,
        Quaternion.imJ_mul, Quaternion.imK_mul]
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals repeat' first | apply sub_mem | apply add_mem | apply mul_mem | assumption
    star_mem' := by rintro x ⟨xr, xi, xj, xk⟩; simp [xr, xi, xj, xk]
    inv_mem' := by
      rintro x ⟨xr, xi, xj, xk⟩
      have h : Quaternion.normSq x ∈ s := by
        rw [Quaternion.normSq_def']
        repeat' first | apply add_mem | apply pow_mem | assumption
      simp [Quaternion.inv_def]
      refine ⟨?_, ?_, ?_, ?_⟩
      all_goals exact mul_mem (inv_mem h) ‹_› }

end QField

def qRatH : QField := QField.ofRat (Rat.castHom ℝ).fieldRange

lemma mem_qRatH {x : ℍ} : x ∈ qRatH ↔
    (∃ a : ℚ, (a : ℝ) = x.re) ∧ (∃ a : ℚ, (a : ℝ) = x.imI) ∧
    (∃ a : ℚ, (a : ℝ) = x.imJ) ∧ (∃ a : ℚ, (a : ℝ) = x.imK) := Iff.rfl

lemma coe_mem_qRatH {x : ℝ} : (x : ℍ) ∈ qRatH ↔ ∃ a : ℚ, (a : ℝ) = x := by
  simp [mem_qRatH]

lemma eq_qRatH_inf : qRat = qRatH ⊓ qReal := by
  refine le_antisymm (qRat_le _) ?_
  rintro x ⟨hx, hx'⟩
  obtain ⟨_, rfl⟩ := mem_qReal.mp hx'
  obtain ⟨a, rfl⟩ := coe_mem_qRatH.mp hx
  exact mem_qRat.mpr ⟨a, (qcoe_ratCast a).symm⟩

def qRatI : QField := qRatH ⊓ qComplex

lemma qRatI_le_qComplex : qRatI ≤ qComplex := inf_le_right
lemma qRatI_le_qRatH : qRatI ≤ qRatH := inf_le_left

lemma mem_qRatI_iff {x : ℍ} : x ∈ qRatI ↔
    (∃ a : ℚ, (a : ℝ) = x.re) ∧ (∃ a : ℚ, (a : ℝ) = x.imI) ∧ x.imJ = 0 ∧ x.imK = 0 := by
  change x ∈ qRatH ∧ x ∈ qComplex ↔ _
  rw [mem_qRatH, mem_qComplex_iff]
  constructor
  · exact fun ⟨⟨ha, hb, _⟩, hc⟩ => ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hj, hk⟩
    exact ⟨⟨ha, hb, ⟨0, by simp [hj]⟩, ⟨0, by simp [hk]⟩⟩, hj, hk⟩

lemma mem_qRatI {x : ℍ} : x ∈ qRatI ↔ ∃ a b : ℚ, ↑a + ↑b * qi = x := by
  rw [mem_qRatI_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hj, hk⟩
    refine ⟨a, b, ?_⟩
    ext <;> simp [ha, hb, hj, hk]
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, by simp⟩, ⟨b, by simp⟩, by simp, by simp⟩

@[simp] lemma qi_mem_qRatI : qi ∈ qRatI := mem_qRatI.mpr ⟨0, 1, by simp⟩
@[simp] lemma qi_mem_qRatH : qi ∈ qRatH := mem_qRatH.mpr ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩

@[simp] lemma qj_mem_qRatH : qj ∈ qRatH :=
  mem_qRatH.mpr ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩⟩

@[simp] lemma qk_mem_qRatH : qk ∈ qRatH := qi_mul_qj ▸ mul_mem qi_mem_qRatH qj_mem_qRatH

end Conjectures.Bsd.SeedEcTower

/-! ### /QMat/Defs.lean (transcribed from source) -/

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

open scoped Quaternion

/-- Quaternion matrices of finite support. -/
structure QMat (ι κ : Type) where
  toMatrix : Matrix ι κ ℍ
  isFinite : ∃ s : Finset ι, ∃ t : Finset κ,
    ∀ ⦃i j⦄, toMatrix i j ≠ 0 → i ∈ s ∧ j ∈ t

/-- Row vectors. Scalar multiplication by quaternions on the left can
be written `QMat.scalar q * v`. -/
abbrev QRow (ι : Type) := QMat Unit ι

/-- Column vectors. -/
abbrev QCol (ι : Type) := QMat ι Unit

namespace QMat

variable {ι κ γ : Type}

instance : CoeFun (QMat ι κ) (fun _ => ι → κ → ℍ) := ⟨fun A => A.toMatrix⟩

theorem toMatrix_injective :
    Function.Injective (toMatrix : QMat ι κ → Matrix ι κ ℍ) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

theorem ext {A B : QMat ι κ} (h : ∀ i j, A i j = B i j) : A = B :=
  toMatrix_injective (Matrix.ext h)

/-- The rows that are not identically zero have indices in `s`. -/
def Rows (A : QMat ι κ) (s : Finset ι) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → i ∈ s

/-- The columns that are not identically zero have indices in `t`. -/
def Cols (A : QMat ι κ) (t : Finset κ) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → j ∈ t

/-- Supported on the given axes. -/
def On (A : QMat ι ι) (s : Finset ι) : Prop := A.Rows s ∧ A.Cols s

theorem exists_rows (A : QMat ι κ) : ∃ s, A.Rows s :=
  let ⟨s, _, h⟩ := A.isFinite; ⟨s, fun _ _ p => (h p).1⟩

theorem exists_cols (A : QMat ι κ) : ∃ t, A.Cols t :=
  let ⟨_, t, h⟩ := A.isFinite; ⟨t, fun _ _ p => (h p).2⟩

theorem exists_on (A : QMat ι ι) : ∃ s, A.On s := by
  classical
  obtain ⟨s, t, h⟩ := A.isFinite
  exact ⟨s ∪ t, fun _ _ p => Finset.mem_union_left _ (h p).1,
    fun _ _ p => Finset.mem_union_right _ (h p).2⟩

section Constructors

open scoped Classical

/-- From a function zero outside a finite rectangle. -/
def of (f : ι → κ → ℍ)
    (h : ∃ s : Finset ι, ∃ t : Finset κ, ∀ ⦃i j⦄, f i j ≠ 0 → i ∈ s ∧ j ∈ t) :

    QMat ι κ := ⟨Matrix.of f, h⟩

@[simp] theorem of_apply (f : ι → κ → ℍ) (h) (i j) : of f h i j = f i j := rfl

/-- Constructor in finite dimensions. -/
def ofMatrix [Finite ι] [Finite κ] (M : Matrix ι κ ℍ) : QMat ι κ :=
  ⟨M, by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    exact ⟨Finset.univ, Finset.univ, by simp⟩⟩

@[simp] theorem ofMatrix_toMatrix [Finite ι] [Finite κ] (A : QMat ι κ) :
    ofMatrix A.toMatrix = A := rfl

@[simp] theorem toMatrix_ofMatrix [Finite ι] [Finite κ] (M : Matrix ι κ ℍ) :
    (ofMatrix M).toMatrix = M := rfl

theorem ofMatrix_apply [Finite ι] [Finite κ] (M : Matrix ι κ ℍ) (i j) :
    ofMatrix M i j = M i j := rfl

/-- Matrix unit times a scalar. -/
def single (i : ι) (j : κ) (q : ℍ) : QMat ι κ :=
  of (fun k l => if k = i ∧ l = j then q else 0)
    ⟨{i}, {j}, by intro k l; split <;> simp_all⟩

theorem single_apply [DecidableEq ι] [DecidableEq κ]
    (i : ι) (j : κ) (q : ℍ) (k l) :
    single i j q k l = if k = i ∧ l = j then q else 0 := by
  unfold single; rw [of_apply]; split <;> rfl

/-- Quaternion as a one-by-one matrix. -/
def scalar (q : ℍ) : QMat Unit Unit := ofMatrix (Matrix.of fun _ _ => q)

@[simp] theorem scalar_apply (q : ℍ) (i j) : scalar q i j = q := rfl

/-- Basis row. -/
def unitRow (i : ι) : QRow ι := single () i 1

/-- Basis column. -/
def unitCol (i : ι) : QCol ι := single i () 1

/-- Coordinate selection matrix: multiply on the left to select rows. -/
def select [Finite ι] (f : ι → κ) : QMat ι κ :=
  of (fun i j => if f i = j then 1 else 0) (by
    let := Fintype.ofFinite ι
    refine ⟨Finset.univ, Finset.univ.image f, ?_⟩
    intro i j
    split
    · rintro -; subst j
      exact ⟨Finset.mem_univ _, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
    · simp)

theorem select_apply [Finite ι] [DecidableEq κ] (f : ι → κ) (i j) :
    select f i j = if f i = j then 1 else 0 := by
  unfold select; rw [of_apply]; split <;> rfl

/-- Local identity on finitely many axes. -/
def diagId (s : Finset ι) : QMat ι ι :=
  of (fun i j => if i ∈ s ∧ i = j then 1 else 0)
    ⟨s, s, by
      intro i j
      split
      · next h => rintro -; exact ⟨h.1, h.2 ▸ h.1⟩
      · simp⟩

theorem diagId_apply [DecidableEq ι] (s : Finset ι) (i j) :
    diagId s i j = if i ∈ s ∧ i = j then 1 else 0 := by
  unfold diagId; rw [of_apply]; split <;> rfl

end Constructors

section Module

/-- Apply a zero-preserving function entrywise. -/
def map (A : QMat ι κ) (f : ℍ → ℍ) (hf : f 0 = 0) : QMat ι κ :=
  of (fun i j => f (A i j)) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨s, t, fun _ _ p => h fun hp => p ((congrArg f hp).trans hf)⟩

@[simp] theorem map_apply (A : QMat ι κ) (f : ℍ → ℍ) (hf) (i j) :
    A.map f hf i j = f (A i j) := rfl

instance : Zero (QMat ι κ) := ⟨of (fun _ _ => 0) ⟨∅, ∅, by simp⟩⟩

instance : Add (QMat ι κ) where
  add A B := of (fun i j => A i j + B i j) (by
    classical
    obtain ⟨s, t, h⟩ := A.isFinite
    obtain ⟨s', t', h'⟩ := B.isFinite
    refine ⟨s ∪ s', t ∪ t', ?_⟩
    intro i j p
    by_cases ha : A i j = 0
    · rw [ha, zero_add] at p
      exact ⟨Finset.mem_union_right _ (h' p).1, Finset.mem_union_right _ (h' p).2⟩

    · exact ⟨Finset.mem_union_left _ (h ha).1, Finset.mem_union_left _ (h ha).2⟩)

instance : Neg (QMat ι κ) := ⟨fun A => A.map Neg.neg neg_zero⟩

instance : SMul ℝ (QMat ι κ) := ⟨fun x A => A.map (x • ·) (smul_zero x)⟩

instance : SMul ℚ (QMat ι κ) := ⟨fun x A => A.map (x • ·) (smul_zero x)⟩

@[simp] theorem zero_apply (i : ι) (j : κ) : (0 : QMat ι κ) i j = 0 := rfl

@[simp] theorem add_apply (A B : QMat ι κ) (i j) : (A+B) i j = A i j + B i j := rfl

@[simp] theorem neg_apply (A : QMat ι κ) (i j) : (-A) i j = -A i j := rfl

@[simp] theorem smul_apply (x : ℝ) (A : QMat ι κ) (i j) :
    (x • A) i j = x • A i j := rfl

@[simp] theorem rat_smul_apply (x : ℚ) (A : QMat ι κ) (i j) :
    (x • A) i j = x • A i j := rfl

instance : AddCommGroup (QMat ι κ) :=
  { add_assoc := fun _ _ _ => ext fun _ _ => add_assoc _ _ _, add_comm := fun _ _ => ext fun _ _ => add_comm _ _, add_zero := fun _ => ext fun _ _ => add_zero _, zero_add := fun _ => ext fun _ _ => zero_add _, neg_add_cancel := fun _ => ext fun _ _ => neg_add_cancel _
    nsmul := fun n A => A.map (n • ·) (smul_zero n)
    zsmul := fun n A => A.map (n • ·) (smul_zero n)
    nsmul_zero := fun _ => ext fun _ _ => zero_smul ℕ _
    nsmul_succ := fun _ _ => ext fun _ _ => succ_nsmul _ _
    zsmul_zero' := fun _ => ext fun _ _ => zero_smul ℤ _
    zsmul_succ' := fun n A => ext fun i j => SubNegMonoid.zsmul_succ' n (A i j)
    zsmul_neg' := fun n A => ext fun i j => SubNegMonoid.zsmul_neg' n (A i j) }

@[simp] theorem nsmul_apply (x : ℕ) (A : QMat ι κ) (i j) :
    (x • A) i j = x • A i j := rfl

@[simp] theorem zsmul_apply (x : ℤ) (A : QMat ι κ) (i j) :
    (x • A) i j = x • A i j := rfl

@[simp] theorem sub_apply (A B : QMat ι κ) (i j) : (A-B) i j = A i j - B i j := by
  simp only [sub_eq_add_neg, add_apply, neg_apply]

instance : Module ℝ (QMat ι κ) :=
  { add_smul := fun r s A => ext fun i j => add_smul r s (A i j)
    smul_zero := fun r => ext fun _ _ => smul_zero r
    smul_add := fun r A B => ext fun i j => smul_add r (A i j) (B i j)
    one_smul := fun _ => ext fun _ _ => one_smul ℝ _
    mul_smul := fun r s A => ext fun i j => mul_smul r s (A i j)
    zero_smul := fun _ => ext fun _ _ => zero_smul ℝ _ }

instance : Module ℚ (QMat ι κ) :=
  { add_smul := fun r s A => ext fun i j => add_smul r s (A i j)
    smul_zero := fun r => ext fun _ _ => smul_zero r
    smul_add := fun r A B => ext fun i j => smul_add r (A i j) (B i j)
    one_smul := fun _ => ext fun _ _ => one_smul ℚ _
    mul_smul := fun r s A => ext fun i j => mul_smul r s (A i j)
    zero_smul := fun _ => ext fun _ _ => zero_smul ℚ _ }

end Module

/-- Rectangular multiplication. -/
def mul (A : QMat ι κ) (B : QMat κ γ) : QMat ι γ :=
  of (fun i j => ∑ᶠ k, A i k * B k j) (by
    obtain ⟨s, hA⟩ := A.exists_rows
    obtain ⟨t, hB⟩ := B.exists_cols
    refine ⟨s, t, ?_⟩
    intro i j p
    obtain ⟨k, hk⟩ : ∃ k, A i k * B k j ≠ 0 := by
      by_contra! h
      exact p (by simp only [h, finsum_zero])
    exact ⟨hA (left_ne_zero_of_mul hk), hB (right_ne_zero_of_mul hk)⟩)

/- Same instance structure as Mathlib `Matrix`: rectangular `HMul` and
square `Mul`, defeq. -/
instance : HMul (QMat ι κ) (QMat κ γ) (QMat ι γ) := ⟨mul⟩
instance : Mul (QMat ι ι) := ⟨mul⟩

theorem mul_apply (A : QMat ι κ) (B : QMat κ γ) (i j) :
    (A * B) i j = ∑ᶠ k, A i k * B k j := rfl

instance [Finite ι] : One (QMat ι ι) := ⟨select id⟩

theorem one_apply [Finite ι] [DecidableEq ι] (i j : ι) :
    (1 : QMat ι ι) i j = if i = j then 1 else 0 :=
  select_apply (id : ι → ι) i j

/-- Conjugate transpose. -/
def adj (A : QMat ι κ) : QMat κ ι :=

  of (fun i j => star (A j i)) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨t, s, fun _ _ p => (h (star_ne_zero.mp p)).symm⟩

instance : Star (QMat ι ι) := ⟨adj⟩

@[simp] theorem star_eq_adj (A : QMat ι ι) : star A = A.adj := rfl

@[simp] theorem adj_apply (A : QMat ι κ) (i j) :
    A.adj i j = star (A j i) := rfl

/-- Real trace. -/
def tr (A : QMat ι ι) : ℝ := ∑ᶠ i, (A i i).re

/-- All entries belong to the given set (including any zero entries
outside matrix support). -/
def EntriesIn (A : QMat ι κ) {S : Type} [SetLike S ℍ] (s : S) : Prop :=
  ∀ i j, A i j ∈ s

end QMat
end Conjectures.Bsd.SeedEcTower

/-! ### /QMat/Algebra.lean (transcribed from source) -/

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.QMat

variable {ι κ γ δ : Type}

instance : StarModule ℝ ℍ where
  star_smul r q := by rw [star_trivial r, Quaternion.star_smul]

section Support

variable {s : Finset ι} {t : Finset κ} {A B : QMat ι κ}

theorem Rows.eq_zero (h : A.Rows s) {i} (hi : i ∉ s) (j : κ) :
    A i j = 0 :=
  Classical.byContradiction fun p => hi (h p)

theorem Cols.eq_zero (h : A.Cols t) {j} (hj : j ∉ t) (i : ι) :
    A i j = 0 :=
  Classical.byContradiction fun p => hj (h p)

theorem Rows.mono (h : A.Rows s) {s'} (hs : s ⊆ s') : A.Rows s' :=
  fun _ _ p => hs (h p)

theorem Cols.mono (h : A.Cols t) {t'} (ht : t ⊆ t') : A.Cols t' :=
  fun _ _ p => ht (h p)

@[simp] theorem rows_univ [Fintype ι] (A : QMat ι κ) : A.Rows Finset.univ :=
  fun _ _ _ => Finset.mem_univ _

@[simp] theorem cols_univ [Fintype κ] (A : QMat ι κ) : A.Cols Finset.univ :=
  fun _ _ _ => Finset.mem_univ _

theorem Rows.add (hA : A.Rows s) (hB : B.Rows s) : (A+B).Rows s := by
  intro i j p
  by_contra hi
  rw [add_apply, hA.eq_zero hi, hB.eq_zero hi, add_zero] at p
  exact p rfl

theorem Rows.smul (hA : A.Rows s) (r : ℝ) : (r • A).Rows s := by
  intro i j p
  by_contra hi
  rw [smul_apply, hA.eq_zero hi, smul_zero] at p
  exact p rfl

theorem Rows.adj (hA : A.Rows s) : A.adj.Cols s :=
  fun _ _ p => hA (star_ne_zero.mp p)

theorem Cols.adj (hA : A.Cols t) : A.adj.Rows t :=
  fun _ _ p => hA (star_ne_zero.mp p)

end Support

section Adjoint

@[simp] theorem adj_adj (A : QMat ι κ) : A.adj.adj = A :=
  ext fun _ _ => star_star _

@[simp] theorem adj_eq_iff {A B : QMat ι κ} : A.adj = B.adj ↔ A = B := by
  exact ⟨fun h => by simpa only [adj_adj] using congrArg adj h, congrArg adj⟩

@[simp] theorem adj_zero : (0 : QMat ι κ).adj = 0 :=
  ext fun _ _ => star_zero ℍ

@[simp] theorem adj_neg (A : QMat ι κ) : (-A).adj = -A.adj :=
  ext fun i j => star_neg (A j i)

@[simp] theorem adj_add (A B : QMat ι κ) : (A+B).adj = A.adj + B.adj :=
  ext fun i j => star_add (A j i) (B j i)

@[simp] theorem adj_sub (A B : QMat ι κ) : (A-B).adj = A.adj - B.adj := by
  simp only [sub_eq_add_neg, adj_add, adj_neg]

@[simp] theorem adj_smul (r : ℝ) (A : QMat ι κ) : (r • A).adj = r • A.adj :=
  ext fun i j => by
    rw [adj_apply, smul_apply, smul_apply, star_smul, star_trivial, adj_apply]

@[simp] theorem adj_one [Finite ι] : (1 : QMat ι ι).adj = 1 := by
  classical
  refine ext fun i j => ?_
  rw [adj_apply, one_apply, one_apply, eq_comm (a := j)]
  split
  · exact star_one _
  · exact star_zero _

end Adjoint

section Mul

theorem mul_apply_of_rows (A : QMat ι κ) {B : QMat κ γ}
    {t} (hB : B.Rows t) (i j) :
    (A * B) i j = ∑ k ∈ t, A i k * B k j :=
  finsum_eq_sum_of_support_subset _ (fun _ p => hB (right_ne_zero_of_mul p))

theorem mul_apply_of_cols {A : QMat ι κ} {t} (hA : A.Cols t) (B : QMat κ γ)
    (i j) :
    (A * B) i j = ∑ k ∈ t, A i k * B k j :=
  finsum_eq_sum_of_support_subset _ (fun _ p => hA (left_ne_zero_of_mul p))

theorem mul_apply_fintype [Fintype κ] (A : QMat ι κ) (B : QMat κ γ) (i j) :
    (A * B) i j = ∑ k, A i k * B k j :=
  mul_apply_of_cols (cols_univ _) _ _ _

theorem Rows.mul {A : QMat ι κ} {s} (hA : A.Rows s) (B : QMat κ γ) :
    (A * B).Rows s := by
  intro i j p
  by_contra hi
  exact p (by simp [mul_apply, hA.eq_zero hi])

theorem Cols.mul {B : QMat κ γ} {t} (hB : B.Cols t) (A : QMat ι κ) :
    (A * B).Cols t := by
  intro i j p
  by_contra hj
  exact p (by simp [mul_apply, hB.eq_zero hj])

@[simp] theorem zero_mul (A : QMat κ γ) :
    (0 : QMat ι κ) * A = 0 :=
  ext fun _ _ => by simp [mul_apply]

@[simp] theorem mul_zero (A : QMat ι κ) :
    A * (0 : QMat κ γ) = 0 :=
  ext fun _ _ => by simp [mul_apply]

@[simp] theorem one_mul [Finite ι] (A : QMat ι κ) :
    (1 : QMat ι ι) * A = A := by
  classical
  let := Fintype.ofFinite ι
  exact ext fun _ _ => by simp [mul_apply_fintype, one_apply]

@[simp] theorem mul_one [Finite κ] (A : QMat ι κ) :
    A * (1 : QMat κ κ) = A := by
  classical
  let := Fintype.ofFinite κ
  exact ext fun _ _ => by simp [mul_apply_fintype, one_apply]

theorem mul_assoc (A : QMat ι κ) (B : QMat κ γ) (C : QMat γ δ) :
    (A * B) * C = A * (B * C) := by
  obtain ⟨t, hA⟩ := A.exists_cols
  obtain ⟨u, hC⟩ := C.exists_rows
  refine ext fun i j => ?_
  simp_rw [mul_apply_of_rows _ hC, mul_apply_of_cols hA,
    mul_apply_of_rows _ hC, Finset.sum_mul, Finset.mul_sum, aux_mul_assoc_quat]
  rw [Finset.sum_comm]

theorem mul_add (A : QMat ι κ) (B C : QMat κ γ) :
    A * (B + C) = A * B + A * C := by
  obtain ⟨t, hA⟩ := A.exists_cols
  exact ext fun _ _ => by
    simp only [add_apply, mul_apply_of_cols hA, aux_mul_add_quat, Finset.sum_add_distrib]

theorem add_mul (A B : QMat ι κ) (C : QMat κ γ) :
    (A + B) * C = A * C + B * C := by
  obtain ⟨t, hC⟩ := C.exists_rows
  exact ext fun _ _ => by
    simp only [add_apply, mul_apply_of_rows _ hC, aux_add_mul_quat, Finset.sum_add_distrib]

@[simp] theorem mul_smul (A : QMat ι κ) (r : ℝ) (B : QMat κ γ) :
    A * (r • B) = r • (A * B) := by
  obtain ⟨t, hA⟩ := A.exists_cols
  exact ext fun _ _ => by
    simp only [mul_apply_of_cols hA, smul_apply, Finset.smul_sum, mul_smul_comm]

@[simp] theorem smul_mul (r : ℝ) (A : QMat ι κ) (B : QMat κ γ) :
    (r • A) * B = r • (A * B) := by
  obtain ⟨t, hB⟩ := B.exists_rows
  exact ext fun _ _ => by
    simp only [mul_apply_of_rows _ hB, smul_apply, Finset.smul_sum, smul_mul_assoc]

@[simp] theorem neg_mul (A : QMat ι κ) (B : QMat κ γ) :
    (-A) * B = -(A * B) := by
  simpa only [neg_one_smul] using smul_mul (-1) A B

@[simp] theorem mul_neg (A : QMat ι κ) (B : QMat κ γ) :
    A * (-B) = -(A * B) := by
  simpa only [neg_one_smul] using mul_smul A (-1) B

theorem sub_mul (A B : QMat ι κ) (C : QMat κ γ) :
    (A-B) * C = A * C - B * C := by
  simp only [sub_eq_add_neg, add_mul, neg_mul]

theorem mul_sub (A : QMat ι κ) (B C : QMat κ γ) :
    A * (B-C) = A * B - A * C := by
  simp only [sub_eq_add_neg, mul_add, mul_neg]

@[simp] theorem adj_mul (A : QMat ι κ) (B : QMat κ γ) :
    (A * B).adj = B.adj * A.adj := by
  obtain ⟨t, hA⟩ := A.exists_cols
  refine ext fun i j => ?_
  rw [adj_apply, mul_apply_of_cols hA, mul_apply_of_rows _ hA.adj]
  simp only [adj_apply, star_sum, star_mul]

instance : NonUnitalRing (QMat ι ι) where
  mul_assoc := mul_assoc
  left_distrib := mul_add
  right_distrib := add_mul
  zero_mul := zero_mul
  mul_zero := mul_zero

instance : StarRing (QMat ι ι) where
  star_involutive := adj_adj
  star_add := adj_add
  star_mul := adj_mul

instance : StarModule ℝ (QMat ι ι) where
  star_smul r A := by rw [star_trivial r]; exact adj_smul r A

instance : IsScalarTower ℝ (QMat ι ι) (QMat ι ι) where
  smul_assoc := smul_mul

instance : SMulCommClass ℝ (QMat ι ι) (QMat ι ι) where
  smul_comm _ _ _ := (mul_smul _ _ _).symm

instance [Finite ι] : Ring (QMat ι ι) where
  one_mul := one_mul
  mul_one := mul_one

instance [Finite ι] : Algebra ℝ (QMat ι ι) :=
  Algebra.ofModule smul_mul (fun r A B => mul_smul A r B)

end Mul

section Trace

theorem tr_of_rows {A : QMat ι ι} {s} (hA : A.Rows s) :
    A.tr = ∑ i ∈ s, (A i i).re :=
  finsum_eq_sum_of_support_subset _ (by
    intro i p
    exact hA (i := i) (j := i) (fun h => p (congrArg (fun q : ℍ => q.re) h)))

theorem tr_of_cols {A : QMat ι ι} {s} (hA : A.Cols s) :
    A.tr = ∑ i ∈ s, (A i i).re :=
  finsum_eq_sum_of_support_subset _ (by
    intro i p
    exact hA (i := i) (j := i) (fun h => p (congrArg (fun q : ℍ => q.re) h)))

theorem tr_fintype [Fintype ι] (A : QMat ι ι) :
    A.tr = ∑ i, (A i i).re :=
  tr_of_rows (rows_univ _)

@[simp] theorem tr_zero : (0 : QMat ι ι).tr = 0 := by
  simp [tr]

@[simp] theorem tr_add (A B : QMat ι ι) : (A+B).tr = A.tr + B.tr := by
  classical
  obtain ⟨s, hA⟩ := A.exists_rows
  obtain ⟨t, hB⟩ := B.exists_rows
  have a : A.Rows (s ∪ t) := hA.mono Finset.subset_union_left
  have b : B.Rows (s ∪ t) := hB.mono Finset.subset_union_right
  rw [tr_of_rows a, tr_of_rows b, tr_of_rows (a.add b)]
  simp only [add_apply, Quaternion.re_add, Finset.sum_add_distrib]

@[simp] theorem tr_smul (r : ℝ) (A : QMat ι ι) : (r • A).tr = r * A.tr := by
  obtain ⟨s, hA⟩ := A.exists_rows
  rw [tr_of_rows (hA.smul r), tr_of_rows hA]
  simp only [smul_apply, Quaternion.re_smul, smul_eq_mul, Finset.mul_sum]

@[simp] theorem tr_neg (A : QMat ι ι) : (-A).tr = -A.tr := by
  simpa only [neg_one_smul, neg_one_mul] using tr_smul (-1) A

@[simp] theorem tr_sub (A B : QMat ι ι) : (A-B).tr = A.tr - B.tr := by
  simp only [sub_eq_add_neg, tr_add, tr_neg]

@[simp] theorem tr_adj (A : QMat ι ι) : A.adj.tr = A.tr := by
  simp [tr]

@[simp] theorem tr_scalar (q : ℍ) : (scalar q).tr = q.re := by
  simp [tr_fintype]

theorem re_sum {α : Type*} (s : Finset α) (f : α → ℍ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on <;> simp_all

theorem re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by
  simp [mul_comm]

theorem tr_mul_comm (A : QMat ι κ) (B : QMat κ ι) : (A*B).tr = (B*A).tr := by
  obtain ⟨s, hA⟩ := A.exists_rows
  obtain ⟨t, hB⟩ := B.exists_rows
  rw [tr_of_rows (hA.mul _), tr_of_rows (hB.mul _)]
  simp_rw [mul_apply_of_rows _ hA, mul_apply_of_rows _ hB, re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => re_mul_comm _ _))

theorem self_add_adj_unit (A : QMat Unit Unit) : A + A.adj = (2 * A.tr) • 1 := by
  refine ext ?_
  rintro ⟨⟩ ⟨⟩
  simp only [add_apply, adj_apply, smul_apply, one_apply, ite_true, tr_fintype]
  ext <;> simp [two_mul]

end Trace

end Conjectures.Bsd.SeedEcTower.QMat

/-! ### /HMat/Defs.lean (transcribed from source) -/

noncomputable section

namespace Conjectures.Bsd.SeedEcTower
open scoped Quaternion

/-- Quaternionic Hermitian matrices of finite support. -/
structure HMat (ι : Type) where
  mat : QMat ι ι
  adj_mat : mat.adj = mat

variable {ι κ : Type}

/-- Entrywise projection onto the real line. -/
def QMat.rePart (M : QMat ι κ) : QMat ι κ :=
  M.map (fun q => (q.re : ℍ)) (by simp)

@[simp] theorem QMat.rePart_apply (M : QMat ι κ) (i j) :
    M.rePart i j = (M i j).re := rfl

namespace HMat

@[simp] theorem adj_mat_simp (A : HMat ι) : A.mat.adj = A.mat := A.adj_mat

instance : CoeFun (HMat ι) (fun _ => ι → ι → ℍ) := ⟨fun A => A.mat⟩

theorem mat_injective : Function.Injective (mat : HMat ι → QMat ι ι) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

@[simp] theorem mat_inj {A B : HMat ι} : A.mat = B.mat ↔ A = B := mat_injective.eq_iff

theorem ext {A B : HMat ι} (h : A.mat = B.mat) : A = B := mat_injective h

theorem ext_apply {A B : HMat ι} (h : ∀ i j, A i j = B i j) : A = B :=
  ext (QMat.ext h)

theorem star_apply (A : HMat ι) (i j) : star (A i j) = A j i :=
  congrArg (fun M : QMat _ _ => M j i) A.adj_mat

/-- Diagonal entry (real). -/
def diagonal (A : HMat ι) (i : ι) : ℝ := (A i i).re

@[simp] theorem coe_diagonal (A : HMat ι) (i) : (A.diagonal i : ℍ) = A i i :=
  (Quaternion.star_eq_self.mp (A.star_apply i i)).symm

/-- Supported on the given axes. -/
def On (A : HMat ι) (s : Finset ι) : Prop := A.mat.On s

/-- All entries belong to a given set. -/
def EntriesIn (A : HMat ι) {S : Type} [SetLike S ℍ] (s : S) : Prop :=
  A.mat.EntriesIn s

/-- Entrywise real part. -/
def rePart (A : HMat ι) : HMat ι := ⟨A.mat.rePart, by
  apply QMat.ext
  intro i j
  simp only [QMat.adj_apply, QMat.rePart_apply]
  rw [Quaternion.star_coe, ← A.star_apply j i]
  simp⟩

@[simp] theorem mat_rePart (A : HMat ι) : A.rePart.mat = A.mat.rePart := rfl

section Module

instance : Zero (HMat ι) := ⟨⟨0, QMat.adj_zero⟩⟩

instance : Add (HMat ι) := ⟨fun A B => ⟨A.mat + B.mat, by simp⟩⟩

instance : Neg (HMat ι) := ⟨fun A => ⟨-A.mat, by simp⟩⟩

instance : Sub (HMat ι) := ⟨fun A B => ⟨A.mat - B.mat, by simp⟩⟩

@[simp] theorem mat_zero : (0 : HMat ι).mat = 0 := rfl

@[simp] theorem mat_add (A B : HMat ι) : (A+B).mat = A.mat + B.mat := rfl

@[simp] theorem mat_neg (A : HMat ι) : (-A).mat = -A.mat := rfl

@[simp] theorem mat_sub (A B : HMat ι) : (A-B).mat = A.mat - B.mat := rfl

instance : SMul ℕ (HMat ι) :=
  ⟨fun x A => ⟨x • A.mat, by
    apply QMat.ext; intro i j
    rw [QMat.adj_apply, QMat.nsmul_apply, QMat.nsmul_apply, star_smul, star_apply]
    rfl⟩⟩

@[simp] theorem mat_nat_smul (x : ℕ) (A : HMat ι) : (x • A).mat = x • A.mat := rfl

instance : SMul ℤ (HMat ι) :=
  ⟨fun x A => ⟨x • A.mat, by
    apply QMat.ext; intro i j
    rw [QMat.adj_apply, QMat.zsmul_apply, QMat.zsmul_apply, star_smul, star_apply]
    rfl⟩⟩

@[simp] theorem mat_int_smul (x : ℤ) (A : HMat ι) : (x • A).mat = x • A.mat := rfl

instance : SMul ℚ (HMat ι) :=
  ⟨fun x A => ⟨x • A.mat, by apply QMat.ext; simp [star_apply]⟩⟩

@[simp] theorem mat_rat_smul (x : ℚ) (A : HMat ι) : (x • A).mat = x • A.mat := rfl

instance : SMul ℝ (HMat ι) :=
  ⟨fun x A => ⟨x • A.mat, by simp⟩⟩

@[simp] theorem mat_smul (x : ℝ) (A : HMat ι) : (x • A).mat = x • A.mat := rfl

instance : AddCommGroup (HMat ι) :=
  mat_injective.addCommGroup mat mat_zero mat_add mat_neg mat_sub
    (fun _ _ => mat_nat_smul ..) (fun _ _ => mat_int_smul ..)

def matAddHom : HMat ι →+ QMat ι ι := ⟨⟨mat, mat_zero⟩, mat_add⟩

instance : Module ℚ (HMat ι) :=
  Function.Injective.module ℚ matAddHom mat_injective mat_rat_smul

instance : Module ℝ (HMat ι) :=
  Function.Injective.module ℝ matAddHom mat_injective mat_smul

def matLinear : HMat ι →ₗ[ℝ] QMat ι ι where
  toFun := mat
  map_add' := mat_add
  map_smul' := mat_smul

@[simp] theorem matLinear_apply (A : HMat ι) : matLinear A = A.mat := rfl

@[simp] theorem mat_sum {γ : Type*} (s : Finset γ) (f : γ → HMat ι) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat :=
  map_sum matAddHom _ _

end Module

section Diagonal

instance [Finite ι] : One (HMat ι) := ⟨⟨1, QMat.adj_one⟩⟩

@[simp] theorem mat_one [Finite ι] : (1 : HMat ι).mat = 1 := rfl

/-- Identity on a finite set of axes. -/
def diagId (s : Finset ι) : HMat ι := ⟨QMat.diagId s, by
  classical
  apply QMat.ext; intro i j
  rw [QMat.adj_apply, QMat.diagId_apply, QMat.diagId_apply]
  by_cases h : i = j
  · subst j; split <;> simp
  simp [h, Ne.symm h]⟩

@[simp] theorem mat_diagId (s : Finset ι) : (diagId s).mat = QMat.diagId s := rfl

/-- Real number as a one-by-one Hermitian matrix. -/
def scalar (x : ℝ) : HMat Unit := ⟨QMat.scalar x, by apply QMat.ext; simp⟩

@[simp] theorem mat_scalar (x : ℝ) : (scalar x).mat = QMat.scalar x := rfl

end Diagonal
end HMat

open scoped Classical in
/-- Diagonal matrix. -/
def QMat.diag [Finite ι] (d : ι → ℍ) : QMat ι ι :=
  .ofMatrix (Matrix.of (fun i j => if i = j then d i else 0))

theorem QMat.diag_apply [Finite ι] [DecidableEq ι] (d : ι → ℍ) (i j) :
    diag d i j = if i = j then d i else 0 := by
  unfold diag; rw [ofMatrix_apply, Matrix.of_apply]; split <;> rfl

namespace HMat

/-- Diagonal matrix. -/
def diag [Finite ι] (d : ι → ℝ) : HMat ι :=
  ⟨QMat.diag (fun i => d i), by
    classical
    apply QMat.ext; intro i j
    rw [QMat.adj_apply, QMat.diag_apply, QMat.diag_apply]
    by_cases h : i = j
    · subst j; simp
    simp [h, Ne.symm h]⟩

@[simp] theorem mat_diag [Finite ι] (d : ι → ℝ) :
    (diag d).mat = QMat.diag (fun i => d i) := rfl

/-- Pull back the form along `M`. -/
def pull (A : HMat ι) (M : QMat ι κ) : HMat κ :=
  ⟨M.adj * A.mat * M, by simp [QMat.mul_assoc]⟩

@[simp] theorem mat_pull (A : HMat ι) (M : QMat ι κ) :
    (A.pull M).mat = M.adj * A.mat * M := rfl

/-- Transform by congruence (pullback along the adjoint). -/
def push (A : HMat ι) (M : QMat κ ι) : HMat κ :=
  ⟨M * A.mat * M.adj, by simp [QMat.mul_assoc]⟩

@[simp] theorem mat_push (A : HMat ι) (M : QMat κ ι) :
    (A.push M).mat = M * A.mat * M.adj := rfl

/-- Select principal submatrix (may repeat indices). -/
def select (A : HMat ι) [Finite κ] (f : κ → ι) : HMat κ :=
  A.push (QMat.select f)

@[simp] theorem mat_select (A : HMat ι) [Finite κ] (f : κ → ι) :
    (A.select f).mat = QMat.select f * A.mat * (QMat.select f).adj := rfl

/-- Restrict to a finite set of axes (result indexed by subtype). -/
def restr (A : HMat ι) (s : Finset ι) : HMat s := A.select Subtype.val

end HMat

/-- Hermitian part. -/
def QMat.herm (M : QMat ι ι) : HMat ι :=
  ⟨(2:ℝ)⁻¹ • (M + M.adj), by simp [add_comm]⟩

@[simp] theorem HMat.mat_herm (M : QMat ι ι) :
    M.herm.mat = (2:ℝ)⁻¹ • (M + M.adj) := rfl

/-- Gram form of the columns (`M^*M`; rank-at-most-one for a row vector). -/
def QMat.sq (M : QMat ι κ) : HMat κ := ⟨M.adj * M, by simp⟩

/-- Gram form of the rows (`MM^*`; rank-at-most-one for a column vector). -/
def QMat.cov (M : QMat ι κ) : HMat ι := ⟨M * M.adj, by simp⟩

namespace HMat

@[simp] theorem mat_sq (M : QMat ι κ) : M.sq.mat = M.adj * M := rfl

@[simp] theorem mat_cov (M : QMat ι κ) : M.cov.mat = M * M.adj := rfl

/-- Real trace. -/
def tr (A : HMat ι) : ℝ := A.mat.tr

/-- Value of the quadratic form at a column vector. -/
def quad (A : HMat ι) (x : QCol ι) : ℝ := (x.adj * A.mat * x).tr

@[simp] theorem zero_quad (x : QCol ι) : (0 : HMat ι).quad x = 0 := by simp [quad]

@[simp] theorem add_quad (A B : HMat ι) (x : QCol ι) :
    (A+B).quad x = A.quad x + B.quad x := by simp [quad, QMat.mul_add, QMat.add_mul]

@[simp] theorem neg_quad (A : HMat ι) (x : QCol ι) :
    (-A).quad x = -A.quad x := by simp [quad]

@[simp] theorem sub_quad (A B : HMat ι) (x : QCol ι) :
    (A-B).quad x = A.quad x - B.quad x := by simp [sub_eq_add_neg]

@[simp] theorem smul_quad (t : ℝ) (A : HMat ι) (x : QCol ι) :
    (t • A).quad x = t * A.quad x := by simp [quad]

@[simp] theorem quad_zero (A : HMat ι) : A.quad 0 = 0 := by simp [quad]

/-- Loewner preorder (proved antisymmetric later). -/
instance : Preorder (HMat ι) := Preorder.lift quad

variable {A B : HMat ι}

theorem le_iff : A ≤ B ↔ ∀ x, A.quad x ≤ B.quad x := Iff.rfl

theorem quad_le (h : A ≤ B) (x) : A.quad x ≤ B.quad x := h x

theorem nonneg_iff : 0 ≤ A ↔ ∀ x, 0 ≤ A.quad x := by simp [le_iff]

theorem quad_nonneg (h : 0 ≤ A) (x) : 0 ≤ A.quad x := nonneg_iff.mp h x

instance : IsOrderedAddMonoid (HMat ι) :=
  Function.Injective.isOrderedAddMonoid quad
    (fun A B => funext (add_quad A B)) Iff.rfl

instance : PosSMulMono ℝ (HMat ι) where
  smul_le_smul_of_nonneg_left t ht A B h x := by
    rw [smul_quad, smul_quad]
    exact mul_le_mul_of_nonneg_left (quad_le h x) ht

/-- Positive definite (not the strict Loewner preorder inequality `0 < A`). -/
def PosDef (A : HMat ι) : Prop :=
  ∀ ⦃x⦄, x ≠ 0 → 0 < A.quad x

theorem PosDef.nonneg (h : A.PosDef) : 0 ≤ A := by
  refine nonneg_iff.mpr fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  exact (h hx).le

/-- Positive definite on a finite set of axes (does *not* imply `A.On s`). -/
def PosDefOn (A : HMat ι) (s : Finset ι) : Prop :=
  ∀ ⦃x : QCol ι⦄, x.Rows s → x ≠ 0 → 0 < A.quad x

end HMat
end Conjectures.Bsd.SeedEcTower

/-! ### /EC/Tower/Color.lean (transcribed from source) -/

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower

inductive Color
  | E
  | M
deriving DecidableEq, Inhabited

instance : Fintype Color := ⟨{.E, .M}, by rintro (_|_) <;> simp⟩

/-- Canonical color of a natural-number axis. -/
def color (i : ℕ) : Color := if i % 2 = 0 then .E else .M

@[simp] lemma color_zero : color 0 = .E := rfl
@[simp] lemma color_one : color 1 = .M := rfl

/-- Axis of a given color. -/
def Color.axis (c : Color) (n : ℕ) : ℕ :=
  match c with
  | .E => 2 * n
  | .M => 2 * n + 1

@[simp] lemma color_axis (c : Color) (n : ℕ) : color (c.axis n) = c := by
  cases c <;> simp [Color.axis, color, Nat.add_mod]

@[simp] lemma Color.axis_div_two (c : Color) (n : ℕ) : c.axis n / 2 = n := by
  cases c <;> unfold Color.axis <;> dsimp <;> omega

@[simp] lemma axis_color (i : ℕ) : (color i).axis (i / 2) = i := by
  unfold color
  split <;> simp only [Color.axis] <;> omega

instance (c : Color) : Infinite {i : ℕ // color i = c} :=
  Infinite.of_injective (fun n => ⟨c.axis n, color_axis _ _⟩) <| by
    intro n m h
    exact (c.axis_div_two n).symm.trans
      ((congrArg (fun i => i.val / 2) h).trans (c.axis_div_two m))

/-- Subring of ℍ closed under adjoint. -/
structure QSubring extends Subring ℍ where
  star_mem' : ∀ {q}, q ∈ carrier → star q ∈ carrier

namespace QSubring

instance : SetLike QSubring ℍ where
  coe K := K.carrier
  coe_injective := by
    rintro ⟨F, h⟩ ⟨G, k⟩ he
    have : F = G := SetLike.ext' he
    cases this; rfl

instance : PartialOrder QSubring where
  le F G := ∀ ⦃x⦄, x ∈ F → x ∈ G
  le_refl _ := fun _ h => h
  le_trans _ _ _ h1 h2 := fun _ hx => h2 (h1 hx)
  le_antisymm F G h1 h2 := SetLike.ext fun x => ⟨fun hx => h1 hx, fun hx => h2 hx⟩

instance : SubringClass QSubring ℍ :=
  { add_mem := fun {S} => S.add_mem'
    one_mem := fun S => S.one_mem'
    zero_mem := fun S => S.zero_mem'
    neg_mem := fun {S} => S.neg_mem'
    mul_mem := fun {S} => S.mul_mem' }

instance : StarMemClass QSubring ℍ where
  star_mem := @star_mem'

end QSubring

def qInt : QSubring where
  toSubring := (Int.castRingHom ℍ).range
  star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x, (star_intCast _).symm⟩

def qIntI : QSubring :=
  { carrier := {x | ∃ a b : ℤ, ↑a + ↑b * qi = x}, add_mem' := by
      rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩; exact ⟨a+c, b+d, by ext <;> simp⟩
    zero_mem' := ⟨0, 0, by simp⟩
    one_mem' := ⟨1, 0, by simp⟩
    neg_mem' := by rintro _ ⟨a,b,rfl⟩; exact ⟨-a, -b, by ext <;> simp⟩
    mul_mem' := by
      rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
      exact ⟨a*c-b*d, a*d+b*c, by ext <;> simp⟩
    star_mem' := by
      rintro _ ⟨a,b,rfl⟩; exact ⟨a, -b, by ext <;> simp⟩ }

lemma mem_qInt {x : ℍ} : x ∈ qInt ↔ ∃ a : ℤ, ↑a = x := Iff.rfl

lemma mem_qIntI {x : ℍ} : x ∈ qIntI ↔ ∃ a b : ℤ, ↑a + ↑b * qi = x := Iff.rfl

lemma qInt_le (F : QSubring) : qInt ≤ F := by
  rintro _ ⟨x,rfl⟩; exact intCast_mem _ _

@[simp] lemma qi_mem_qIntI : qi ∈ qIntI := mem_qIntI.mpr ⟨0,1,by simp⟩

lemma qInt_subset_qRat : (qInt : Set ℍ) ⊆ qRat := by
  rintro _ ⟨x,rfl⟩; exact intCast_mem _ _

lemma qIntI_subset_qRatI : (qIntI : Set ℍ) ⊆ qRatI := by
  rintro _ ⟨x,y,rfl⟩
  exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) qi_mem_qRatI)

namespace Color

open scoped Classical in
def intCoeff (gauss : Prop) (c : Color) : QSubring :=
  match c with
  | .E => qInt
  | .M => if gauss then qIntI else qInt

def coeff : Color → QField
  | .E => qRat
  | .M => qRatI

def tintCoeff : Color → QField
  | .E => qReal
  | .M => qComplex

variable {g : Prop}

@[simp] lemma intCoeff_E (g : Prop) : intCoeff g E = qInt := rfl
lemma intCoeff_M (hg : g) : intCoeff g M = qIntI := by simp [intCoeff,hg]

lemma intCoeff_of_not (hg : ¬g) (c) : intCoeff g c = qInt := by
  cases c <;> simp [intCoeff,hg]

@[simp] lemma intCoeff_true_M : intCoeff True M = qIntI := intCoeff_M trivial
@[simp] lemma intCoeff_false (c) : intCoeff False c = qInt := intCoeff_of_not not_false c

@[simp] lemma coeff_E : coeff E = qRat := rfl
@[simp] lemma coeff_M : coeff M = qRatI := rfl
@[simp] lemma tintCoeff_E : tintCoeff E = qReal := rfl
@[simp] lemma tintCoeff_M : tintCoeff M = qComplex := rfl

lemma intCoeff_mono {g h : Prop} (gh : g → h) (c) : intCoeff g c ≤ intCoeff h c := by
  by_cases hg : g
  · have : g = h := propext ⟨gh, fun _ => hg⟩
    rw [this]
  · rw [intCoeff_of_not hg]; apply qInt_le

lemma intCoeff_subset (c) : (intCoeff g c : Set ℍ) ⊆ c.coeff := by
  refine Set.Subset.trans (intCoeff_mono (h := True) (fun _ => trivial) c) ?_
  cases c
  · exact qInt_subset_qRat
  · rw [intCoeff_true_M]; exact qIntI_subset_qRatI

lemma coeff_le_tintCoeff (c : Color) : c.coeff ≤ c.tintCoeff := by
  cases c
  · exact qRat_le _
  · exact qRatI_le_qComplex

lemma coeff_le_qRatI (c : Color) : c.coeff ≤ qRatI := by
  cases c
  · exact qRat_le _
  · exact le_refl _

lemma qReal_le_tintCoeff (c : Color) : qReal ≤ c.tintCoeff := by
  cases c
  · exact le_refl _
  · exact qReal_le_qComplex

lemma tintCoeff_le_qComplex (c : Color) : c.tintCoeff ≤ qComplex := by
  cases c
  · exact qReal_le_qComplex
  · exact le_refl _

end Color

namespace QMat

variable {ι κ : Type} {S : Type} [SetLike S ℍ] {C : Type}

/-- Entries vanish across colors; in each color belong to `K` of that color. -/
structure Graded (A : QMat ι κ) (K : C → S) (c : ι → C) (d : κ → C) : Prop where
  color ⦃i j⦄ : A i j ≠ 0 → c i = d j
  mem (i j) : A i j ∈ K (c i)

/-- Entries vanish across colors (no coefficient condition). -/
abbrev Colored (A : QMat ι κ) (c : ι → C) (d : κ → C) : Prop :=
  A.Graded (fun _ => (⊤ : QField)) c d

/-- Integral coefficients. Gaussian allowed only for color M if `gauss` holds. -/
abbrev Integral (A : QMat ι κ) (gauss : Prop) (c : ι → Color) (d : κ → Color) : Prop :=
  A.Graded (Color.intCoeff gauss) c d

/-- Coefficients for division tower. -/
abbrev Allowed (A : QMat ℕ ℕ) : Prop := A.Graded Color.coeff color color

/-- Coefficients for division tower, extending to real scalars. -/
abbrev Tint (A : QMat ℕ ℕ) : Prop := A.Graded Color.tintCoeff color color

/-- Row with division tower coefficients and given color (zero permitted). -/
abbrev Ray (x : QRow ℕ) (c : Color) : Prop :=
  x.Graded Color.coeff (fun _ => c) color

/-- Row with real-extended division tower coefficients and given color (zero permitted). -/
abbrev TintRay (x : QRow ℕ) (c : Color) : Prop :=
  x.Graded Color.tintCoeff (fun _ => c) color

namespace Graded

variable {K : C → S} {c : ι → C} {d : κ → C} {A B : QMat ι κ}

lemma mono {S' : Type} [SetLike S' ℍ] {K' : C → S'}
    (h : A.Graded K c d) (hle : ∀ i, (K i : Set ℍ) ⊆ K' i) :
    A.Graded K' c d :=
  ⟨h.color, fun i j => hle _ (h.mem i j)⟩

lemma colored (h : A.Graded K c d) : A.Colored c d :=
  ⟨h.color, fun _ _ => trivial⟩

lemma coeff {c : ι → Color} {d : κ → Color}
    {g : Prop} (h : A.Integral g c d) : A.Graded Color.coeff c d :=
  h.mono Color.intCoeff_subset

lemma tint {c : ι → Color} {d : κ → Color}
    (h : A.Graded Color.coeff c d) : A.Graded Color.tintCoeff c d :=
  h.mono Color.coeff_le_tintCoeff

lemma entriesIn {S' : Type} [SetLike S' ℍ] {F : S'}
    (h : A.Graded K c d) (hle : ∀ i, (K i : Set ℍ) ⊆ F) : A.EntriesIn F :=
  fun i j => hle _ (h.mem i j)

lemma eq_zero (h : A.Graded K c d) {i j} (hne : c i ≠ d j) : A i j = 0 :=
  not_ne_iff.mp (fun nz => hne (h.color nz))

variable [SubringClass S ℍ]

lemma mem' (h : A.Graded K c d) (i j) : A i j ∈ K (d j) := by
  by_cases he : c i = d j
  · rw [← he]; exact h.mem i j
  · rw [h.eq_zero he]; exact zero_mem _

lemma adj [StarMemClass S ℍ] (h : A.Graded K c d) : A.adj.Graded K d c :=
  ⟨fun _ _ nz => (h.color (star_ne_zero.mp nz)).symm, fun i j => star_mem (h.mem' j i)⟩

lemma zero : (0 : QMat ι κ).Graded K c d :=
  ⟨fun _ _ h => (h rfl).elim, fun _ _ => zero_mem _⟩

lemma add (ha : A.Graded K c d) (hb : B.Graded K c d) : (A+B).Graded K c d := by
  refine ⟨?_, fun i j => add_mem (ha.mem i j) (hb.mem i j)⟩
  intro i j nz
  by_contra h
  exact nz (by rw [add_apply, ha.eq_zero h, hb.eq_zero h, add_zero])

lemma neg (h : A.Graded K c d) : (-A).Graded K c d :=
  ⟨fun _ _ nz => h.color (neg_ne_zero.mp nz), fun i j => neg_mem (h.mem i j)⟩

lemma sub (ha : A.Graded K c d) (hb : B.Graded K c d) : (A-B).Graded K c d := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

/-- Additive subgroup with given grading. -/
def addSubgroup (K : C → S) (c : ι → C) (d : κ → C) :
    AddSubgroup (QMat ι κ) :=
  { carrier := {A | A.Graded K c d}, add_mem' := add, zero_mem' := zero, neg_mem' := neg }

lemma sum {α : Type*} {s : Finset α} {f : α → QMat ι κ}
    (h : ∀ i ∈ s, (f i).Graded K c d) : (∑ i ∈ s, f i).Graded K c d :=
  (addSubgroup K c d).sum_mem h

lemma nsmul (h : A.Graded K c d) (n : ℕ) : (n • A).Graded K c d :=
  (addSubgroup K c d).nsmul_mem h n

lemma zsmul (h : A.Graded K c d) (n : ℤ) : (n • A).Graded K c d :=
  (addSubgroup K c d).zsmul_mem h n

lemma smul_of_mem (h : A.Graded K c d) {r : ℝ} (hr : ∀ i, (r : ℍ) ∈ K (c i)) :
    (r • A).Graded K c d := by
  refine ⟨fun i j nz => h.color ?_, fun i j => ?_⟩
  · exact fun hz => nz (by rw [smul_apply, hz, smul_zero])
  · rw [smul_apply, Algebra.smul_def]
    exact mul_mem (hr i) (h.mem i j)

lemma smul {c : ι → Color} {d : κ → Color}
    (h : A.Graded Color.tintCoeff c d) (r : ℝ) :
    (r • A).Graded Color.tintCoeff c d :=
  h.smul_of_mem fun _ => Color.qReal_le_tintCoeff _ (coe_mem_qReal r)

lemma rat_smul {F : C → QField} (h : A.Graded F c d) (r : ℚ) :
    (r • A).Graded F c d := by
  refine ⟨fun i j nz => h.color ?_, fun i j => ?_⟩
  · exact fun hz => nz (by rw [rat_smul_apply, hz, smul_zero])
  · rw [rat_smul_apply, Rat.smul_def]
    exact mul_mem (SubfieldClass.ratCast_mem _ _) (h.mem i j)

lemma mul {γ : Type} {E : QMat κ γ} {e : γ → C}
    (ha : A.Graded K c d) (he : E.Graded K d e) :
    (A * E).Graded K c e := by
  constructor
  · intro i j nz
    obtain ⟨k,hk⟩ : ∃ k, A i k * E k j ≠ 0 := by
      by_contra! h
      exact nz (by rw [mul_apply]; simp [h])
    exact (ha.color (left_ne_zero_of_mul hk)).trans (he.color (right_ne_zero_of_mul hk))
  · intro i j
    rw [mul_apply]
    obtain ⟨s,hs⟩ := A.exists_cols
    rw [finsum_eq_sum_of_support_subset _ (s := s) (fun k hk => hs (left_ne_zero_of_mul hk))]
    refine sum_mem fun k _ => ?_
    by_cases h : c i = d k
    · exact mul_mem (ha.mem i k) (h.symm ▸ he.mem k j)
    · simp [ha.eq_zero h]

lemma single {i j} (h : c i = d j) {x : ℍ} (hx : x ∈ K (c i)) :
    (single i j x).Graded K c d := by
  classical
  constructor
  · intro k l nz
    rw [single_apply] at nz
    split at nz
    · next h' => rw [h'.1, h'.2]; exact h
    · exact (nz rfl).elim
  · intro k l
    rw [single_apply]
    split
    · next h' => rw [h'.1]; exact hx
    · exact zero_mem _

lemma unitRow (i : ι) : (unitRow i).Graded K (fun _ => c i) c := by
  apply single
  · rfl
  · exact one_mem _

lemma unitCol (i : ι) : (unitCol i).Graded K c (fun _ => c i) := by
  apply single
  · rfl
  · exact one_mem _

omit [SubringClass S ℍ] in
lemma scalar {x : ℍ} {a : C} (hx : x ∈ K a) :
    (scalar x).Graded K (fun _ => a) (fun _ => a) :=
  ⟨fun _ _ _ => rfl, fun _ _ => hx⟩

lemma diagId (s : Finset ι) : (diagId s).Graded K c c := by
  classical
  constructor
  · intro i j nz
    rw [diagId_apply] at nz
    split at nz
    · next h => rw [h.2]
    · exact (nz rfl).elim
  · intro i j
    rw [diagId_apply]; split
    · exact one_mem _
    · exact zero_mem _

lemma select [Finite ι] {f : ι → κ} (hf : ∀ i, d (f i) = c i) :
    (select f).Graded K c d := by
  classical
  constructor
  · intro i j nz
    rw [select_apply] at nz
    split at nz
    · next h => rw [← h, hf]
    · exact (nz rfl).elim
  · intro i j
    rw [select_apply]; split
    · exact one_mem _
    · exact zero_mem _

lemma one [Finite ι] : (1 : QMat ι ι).Graded K c c :=
  select (f := id) fun _ => rfl

end Graded

end QMat
end Conjectures.Bsd.SeedEcTower

/-! ### /EC/Tower/Width.lean (transcribed from source) -/

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower

variable {ι κ : Type} {S : Type} [SetLike S ℍ] {C : Type}

namespace HMat

/-- Entries vanish across colors; in each color belong to `K` of that color. -/
def Graded (A : HMat ι) (K : C → S) (c : ι → C) : Prop :=
  A.mat.Graded K c c

/-- Entries vanish across colors (no coefficient condition). -/
abbrev Colored (A : HMat ι) (c : ι → C) : Prop :=
  A.Graded (fun _ => (⊤ : QField)) c

/-- Integral coefficients. Gaussian allowed only for color M if `gauss` holds. -/
abbrev Integral (A : HMat ι) (gauss : Prop) (c : ι → Color) : Prop :=
  A.Graded (Color.intCoeff gauss) c

/-- Coefficients for division tower. -/
abbrev Allowed (A : HMat ℕ) : Prop := A.Graded Color.coeff color

/-- Coefficients for division tower, extending to real scalars. -/
abbrev Tint (A : HMat ℕ) : Prop := A.Graded Color.tintCoeff color

/-- Widths permitted by ordinary standard line API. -/
structure Standard (A : HMat ι) (gauss : Prop) (c : ι → Color) : Prop where
  integral : A.Integral gauss c
  offdiag ⦃i j⦄ : i ≠ j → (2:ℝ)⁻¹ • A i j ∈ Color.intCoeff gauss (c i)

/-- All coefficients even. -/
structure Doubled (A : HMat ι) (gauss : Prop) (c : ι → Color) : Prop where
  half : ((2:ℝ)⁻¹ • A).Integral gauss c

/-- Division tower width on given axes (may have any sign). -/
structure Width (A : HMat ℕ) (s : Finset ℕ) : Prop where
  allowed : A.Allowed
  on : A.On s

/-- Division tower width for a rank-one step (zero width permitted). -/
def Step (A : HMat ℕ) : Prop :=
  ∃ (c : Color) (u : QRow ℕ) (q : ℚ), u.Ray c ∧ 0 < q ∧ A = q • u.sq

end HMat

variable {K : C → S} {c : ι → C} {d : κ → C} {A B : HMat ι}

namespace HMat.Graded

lemma mat (h : A.Graded K c) : A.mat.Graded K c c := h

lemma mem (h : A.Graded K c) (i j) : A i j ∈ K (c i) := h.mat.mem i j

lemma color (h : A.Graded K c) ⦃i j⦄ (nz : A i j ≠ 0) : c i = c j := h.mat.color nz

lemma mono {S' : Type} [SetLike S' ℍ] {K' : C → S'}
    (h : A.Graded K c) (hle : ∀ i, (K i : Set ℍ) ⊆ K' i) :
    A.Graded K' c := h.mat.mono hle

lemma colored (h : A.Graded K c) : A.Colored c := h.mat.colored

lemma coeff {c : ι → Color} {g : Prop} (h : A.Integral g c) :
    A.Graded Color.coeff c := h.mat.coeff

lemma tint {c : ι → Color} (h : A.Graded Color.coeff c) :
    A.Graded Color.tintCoeff c := h.mat.tint

lemma entriesIn {S' : Type} [SetLike S' ℍ] {F : S'}
    (h : A.Graded K c) (hle : ∀ i, (K i : Set ℍ) ⊆ F) : A.EntriesIn F :=
  h.mat.entriesIn hle

lemma rat_smul {F : C → QField} (h : A.Graded F c) (r : ℚ) :
    (r • A).Graded F c := h.mat.rat_smul r

lemma smul {c : ι → Color} (h : A.Graded Color.tintCoeff c) (r : ℝ) :
    (r • A).Graded Color.tintCoeff c := h.mat.smul r

lemma scalar {x : ℝ} {a : C} (hx : (x:ℍ) ∈ K a) :
    (scalar x).Graded K (fun _ => a) := QMat.Graded.scalar hx

lemma width {A : HMat ℕ} {s} (h : A.Allowed) (hs : A.On s) : A.Width s := ⟨h,hs⟩

variable [SubringClass S ℍ]

lemma zero : (0 : HMat ι).Graded K c := QMat.Graded.zero

lemma add (ha : A.Graded K c) (hb : B.Graded K c) : (A+B).Graded K c := ha.mat.add hb.mat

lemma neg (h : A.Graded K c) : (-A).Graded K c := h.mat.neg

lemma sub (ha : A.Graded K c) (hb : B.Graded K c) : (A-B).Graded K c := ha.mat.sub hb.mat

lemma sum {α : Type*} {s : Finset α} {f : α → HMat ι}
    (h : ∀ i ∈ s, (f i).Graded K c) : (∑ i ∈ s, f i).Graded K c := by
  rw [Graded, mat_sum]
  exact QMat.Graded.sum fun i hi => (h i hi).mat

lemma nsmul (h : A.Graded K c) (n : ℕ) : (n • A).Graded K c := h.mat.nsmul n

lemma zsmul (h : A.Graded K c) (n : ℤ) : (n • A).Graded K c := h.mat.zsmul n

lemma smul_of_mem (h : A.Graded K c) {r : ℝ} (hr : ∀ i, (r : ℍ) ∈ K (c i)) :
    (r • A).Graded K c := h.mat.smul_of_mem hr

lemma diagId (s : Finset ι) : (diagId s).Graded K c := QMat.Graded.diagId s

lemma one [Finite ι] : (1 : HMat ι).Graded K c := QMat.Graded.one

variable [StarMemClass S ℍ]

lemma pull {P : QMat ι κ} (ha : A.Graded K c) (hp : P.Graded K c d) :
    (A.pull P).Graded K d := (hp.adj.mul ha.mat).mul hp

lemma push {P : QMat κ ι} (ha : A.Graded K c) (hp : P.Graded K d c) :
    (A.push P).Graded K d := (hp.mul ha.mat).mul hp.adj

lemma select [Finite κ] {f : κ → ι} (ha : A.Graded K c) (hf : ∀ i, c (f i) = d i) :
    (A.select f).Graded K d := ha.push (.select hf)

lemma restr (ha : A.Graded K c) (s : Finset ι) :
    (A.restr s).Graded K (fun i => c i) := by
  unfold HMat.restr
  exact ha.select (fun _ => rfl)

end HMat.Graded

variable [SubringClass S ℍ]

lemma QMat.Graded.diag [Finite ι] {x : ι → ℍ} (hx : ∀ i, x i ∈ K (c i)) :
    (diag x).Graded K c c := by
  classical
  constructor
  · intro i j nz
    rw [diag_apply] at nz
    split at nz
    · next h => rw [h]
    · exact (nz rfl).elim
  · intro i j
    rw [diag_apply]; split
    · exact hx i
    · exact zero_mem _

lemma HMat.Graded.diag [Finite ι] {x : ι → ℝ} (hx : ∀ i, (x i : ℍ) ∈ K (c i)) :
    (diag x).Graded K c := QMat.Graded.diag hx

variable [StarMemClass S ℍ] {M : QMat ι κ}

lemma QMat.Graded.sq (h : M.Graded K c d) : M.sq.Graded K d := h.adj.mul h

lemma QMat.Graded.cov (h : M.Graded K c d) : M.cov.Graded K c := h.mul h.adj

lemma QMat.Graded.herm {F : C → QField} {M : QMat ι ι} (h : M.Graded F c c) :
    M.herm.Graded F c := by
  rw [HMat.Graded, HMat.mat_herm]
  apply (h.add h.adj).smul_of_mem
  intro i
  simp only [Quaternion.coe_inv]
  exact inv_mem (ofNat_mem _ _)

end Conjectures.Bsd.SeedEcTower

/-! ### EC/Tower/ColorCurve.lean (curve of a color; aux via verified EC01b) -/

namespace Conjectures.Bsd.SeedEcTower

namespace Curve
/-- The auxiliary curve M. -/
abbrev aux : Curve := Conjectures.Bsd.SeedEC.Curve.aux
end Curve

/-- Curve of a given color. -/
def Color.curve (c : Color) (E : Curve) : Curve :=
  match c with
  | .E => E
  | .M => Curve.aux

@[simp] lemma Color.curve_E (E : Curve) : Color.E.curve E = E := rfl
@[simp] lemma Color.curve_M (E : Curve) : Color.M.curve E = Curve.aux := rfl

end Conjectures.Bsd.SeedEcTower


/-! ### /EC/Tower/Defs.lean (transcribed from source) -/

noncomputable section

open scoped TensorProduct

namespace Conjectures.Bsd.SeedEcTower

structure Tower where
  E : Curve
  A : Type
  [commRing : CommRing A]
  [algebra : Algebra KB A]
  [nontrivial : Nontrivial A]
  [countable : Countable A]
  /-- Section spaces (zero if width not allowed). -/
  H : HMat ℕ → Submodule KB A
  /-- Subspaces from a given ordinary level, using standard lines at `n^2 • W`. -/
  level : ℕ → HMat ℕ → Submodule KB A
  pull : QMat ℕ ℕ → A →ₐ[KB] A
  pts : Set (A →ₐ[KB] KB)
  sx : ℕ → A
  sy : ℕ → A
  sz : ℕ → A

namespace Tower

instance (T : Tower) : CommRing T.A := T.commRing
instance (T : Tower) : Algebra KB T.A := T.algebra
instance (T : Tower) : Nontrivial T.A := T.nontrivial
instance (T : Tower) : Countable T.A := T.countable

variable (T : Tower)

/-- No common zero. -/
def Bpf (s t : T.A) : Prop :=
  ∀ p ∈ T.pts, p s ≠ 0 ∨ p t ≠ 0

/-- Two sections with no common zero; no explicit width condition. -/
structure Pencil (W : HMat ℕ) (s t : T.A) : Prop where
  left : s ∈ T.H W
  right : t ∈ T.H W
  bpf : T.Bpf s t

/-- Multiplication, factored through the tensor product. -/
def tensorMul (W V : HMat ℕ) :
    ((T.H W) ⊗[KB] (T.H V)) →ₗ[KB] T.A :=
  (LinearMap.mul' KB T.A).comp (TensorProduct.map (T.H W).subtype (T.H V).subtype)

@[simp] lemma tensorMul_tmul {W V : HMat ℕ} (s : T.H W) (t : T.H V) :
    T.tensorMul W V (s ⊗ₜ t) = (s : T.A) * (t : T.A) := by
  simp [tensorMul]

abbrev curve (i : ℕ) := (color i).curve T.E

class BasicLaws : Prop where
  pts_ext {s t : T.A} : (∀ p ∈ T.pts, p s = p t) → s = t
  H_zero : T.H 0 = 1
  mul_mem {W V} {s t} : s ∈ T.H W → t ∈ T.H V → s * t ∈ T.H (W+V)
  allowed {W} {s} : s ∈ T.H W → s ≠ 0 → W.Allowed
  pull_mem {P : QMat ℕ ℕ} {W} {s} : P.Allowed → s ∈ T.H W → T.pull P s ∈ T.H (W.pull P)

  pull_pts {P : QMat ℕ ℕ} {p} : P.Allowed → p ∈ T.pts → p.comp (T.pull P) ∈ T.pts
  pull_pull {P Q : QMat ℕ ℕ} (hQ : Q.Allowed) (hP : P.Allowed) (s) :
    T.pull Q (T.pull P s) = T.pull (P * Q) s
  pull_diagId {W : HMat ℕ} {I} {s} : W.On I → s ∈ T.H W → T.pull (.diagId I) s = s

  sx_mem (i) : T.sx i ∈ T.H ((2:ℕ) • HMat.diagId {i})
  sy_mem (i) : T.sy i ∈ T.H ((3:ℕ) • HMat.diagId {i})
  sz_mem (i) : T.sz i ∈ T.H (.diagId {i})
  sx_bpf (i) : T.Bpf (T.sx i) (T.sz i)
  sy_bpf (i) : T.Bpf (T.sy i) (T.sz i)
  s_equation (i) : T.sy i ^ 2 =
    T.sx i ^ 3 + (T.curve i).a * T.sx i * T.sz i ^ 4 + (T.curve i).b * T.sz i ^ 6
  pull_coords {P : QMat ℕ ℕ} {i j} :
    P.Allowed → QMat.unitRow i * P = QMat.unitRow j →
    T.pull P (T.sx i) = T.sx j ∧ T.pull P (T.sy i) = T.sy j ∧ T.pull P (T.sz i) = T.sz j

  /-- Künneth surjectivity. -/
  tensorMul_range {W V : HMat ℕ} {I J} :
    W.Width I → V.Width J → Disjoint I J → (T.tensorMul W V).range = T.H (W+V)
  tensorMul_injective {W V : HMat ℕ} {I J} :
    W.Width I → V.Width J → Disjoint I J → Function.Injective (T.tensorMul W V)

export BasicLaws (pts_ext H_zero mul_mem allowed pull_mem pull_pts pull_pull pull_diagId
  sx_mem sy_mem sz_mem sx_bpf sy_bpf s_equation pull_coords tensorMul_range tensorMul_injective)

class Laws : Prop extends T.BasicLaws where
  nonneg {W} {s} : s ∈ T.H W → s ≠ 0 → 0 ≤ W
  pull_congr {P Q : QMat ℕ ℕ} {W} {s} :
    P.Allowed → Q.Allowed → s ∈ T.H W → W.mat * P = W.mat * Q → T.pull P s = T.pull Q s
  exists_pencil {W : HMat ℕ} : W.Step → ∃ s t, T.Pencil W s t
  /-- Exactness at the middle of the pencil Koszul complex. -/
  pencil_kernel {W V} {s t a b} : T.Pencil W s t → a ∈ T.H V → b ∈ T.H V →
    s*b = t*a → ∃ u ∈ T.H (V-W), a = s*u ∧ b = t*u
  /-- Exactness at the right under strict positivity in the pencil direction. -/
  pencil_lift {W V} {s t a} : T.Pencil W s t → W.Step → a ∈ T.H V →
    (∃ r : ℝ, 2 < r ∧ r • W ≤ V) →
    ∃ u ∈ T.H (V-W), ∃ v ∈ T.H (V-W), a = s*u + t*v

export Laws (nonneg pull_congr exists_pencil pencil_kernel pencil_lift)

end Tower
end Conjectures.Bsd.SeedEcTower

/-! ### /C03/Lit/DivFilter.lean (transcribed from source) -/

namespace Conjectures.Bsd.SeedEcTower

open Filter

/-- Eventually for sufficiently divisible (positive) D. -/
def divFilter : Filter ℕ where
  sets := {s | ∃ n : ℕ, 0 < n ∧ ∀ D, 0 < D → n ∣ D → D ∈ s}
  univ_sets := ⟨1, Nat.zero_lt_one, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨n, hn, h⟩ hst
    exact ⟨n, hn, fun _ h₁ h₂ => hst (h _ h₁ h₂)⟩
  inter_sets := by
    rintro s t ⟨m, hm, h⟩ ⟨n, hn, g⟩
    exact ⟨m*n, Nat.mul_pos hm hn, fun D hD h' =>
      ⟨h D hD (Nat.dvd_trans (Nat.dvd_mul_right ..) h'),
       g D hD (Nat.dvd_trans (Nat.dvd_mul_left ..) h')⟩⟩

lemma eventually_divFilter {P : ℕ → Prop} :
    (∀ᶠ D in divFilter, P D) ↔ ∃ n : ℕ, 0 < n ∧ ∀ D, 0 < D → n ∣ D → P D := Iff.rfl

lemma divFilter.eventually_pos : ∀ᶠ D in divFilter, 0 < D :=
  ⟨1, Nat.zero_lt_one, fun _ h _ => h⟩

lemma divFilter.eventually_dvd {n : ℕ} (hn : 0 < n) : ∀ᶠ D in divFilter, n ∣ D :=
  ⟨n, hn, fun _ _ h => h⟩

instance : divFilter.NeBot := by
  rw [neBot_iff]
  intro h
  have : ∀ᶠ _ in divFilter, False := by simp [h]
  obtain ⟨n, hn, h⟩ := eventually_divFilter.mp this
  exact h n hn (Nat.dvd_refl _)

lemma divFilter.le_atTop : divFilter ≤ atTop := by
  intro s hs
  obtain ⟨n, h⟩ := mem_atTop_sets.mp hs
  exact ⟨n+1, Nat.succ_pos _, fun D hD h' =>
    h D (Nat.le_trans (Nat.le_succ n) (Nat.le_of_dvd hD h'))⟩

end Conjectures.Bsd.SeedEcTower

/-! ### /EC/Tower/Levels.lean (transcribed from source) -/

noncomputable section

open Filter

namespace Conjectures.Bsd.SeedEcTower.Tower

/-- At positive level `D`, `T.level D W` consists of sections represented by
the standard line of width `D^2 • W` (zero space if not standard). -/
class Levels (T : Tower) : Prop where
  level_le (D W) : T.level D W ≤ T.H W
  eventually_level {W s} : s ∈ T.H W → ∀ᶠ D in divFilter, s ∈ T.level D W
  finite_level (D W) : FiniteDimensional KB (T.level D W)
  mul_level {D W V s t} :
    s ∈ T.level D W → t ∈ T.level D V → s * t ∈ T.level D (W + V)
  level_zero {D} : 0 < D → T.level D 0 = 1
  level_mono {D D'} (hD' : 0 < D') (h : D ∣ D') (W) :
    T.level D W ≤ T.level D' W
  level_standard {D W s} :
    s ∈ T.level D W → s ≠ 0 → 0 < D ∧ ((D^2) • W).Standard True color

export Levels (level_le eventually_level finite_level mul_level level_zero level_mono level_standard)

variable {T : Tower} [T.Levels] {D : ℕ} {W : HMat ℕ} {s : T.A}

lemma one_level (hD : 0 < D) : (1 : T.A) ∈ T.level D 0 := by
  rw [T.level_zero hD, Submodule.mem_one]; exact ⟨1,map_one _⟩

lemma pow_level (hD : 0 < D) (h : s ∈ T.level D W) (n : ℕ) :
    s ^ n ∈ T.level D (n • W) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact T.one_level hD
  | succ n ih => rw [pow_succ, succ_nsmul]; exact T.mul_level ih h

lemma exists_level (h : s ∈ T.H W) : ∃ D > 0, s ∈ T.level D W :=
  (divFilter.eventually_pos.and (T.eventually_level h)).exists

end Conjectures.Bsd.SeedEcTower.Tower

/-! ### EC/Tower/Integral.lean: mem_qIntI_iff (source support lemma) -/

namespace Conjectures.Bsd.SeedEcTower

lemma mem_qIntI_iff {x : ℍ} : x ∈ qIntI ↔
    (∃ a : ℤ, (a:ℝ) = x.re) ∧ (∃ b : ℤ, (b:ℝ) = x.imI) ∧ x.imJ = 0 ∧ x.imK = 0 := by
  rw [mem_qIntI]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,by simp⟩, ⟨b,by simp⟩, by simp, by simp⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩,hj,hk⟩
    exact ⟨a,b,by ext <;> simp [ha,hb,hj,hk]⟩

end Conjectures.Bsd.SeedEcTower

namespace Conjectures.Goldbach

open scoped Quaternion

/-- TOWER export carrier V2: QSubring.ratCast_mem_denom
(source EC/Tower/Integral.lean:141-147), with QSubring.denom D inlined as
the existence of n in D with n smul x in K, and QSubring relaxed to
Subring (Quaternion ℝ) (the source proof only uses intCast_mem and nsmul).
Mathlib-only statement, unused by the earlier TOWER a/b carriers. -/
theorem BsdClosureExportTowerV2 :
    ∀ (K : Subring (Quaternion ℝ)) (q : ℚ) (D : Submonoid ℕ),
      q.den ∈ D → ∃ n ∈ D, n • ((q : ℚ) : Quaternion ℝ) ∈ K := by
  intro K q D hq
  refine ⟨q.den, hq, ?_⟩
  have h : q.den • (q : ℍ) = q.num := by
    simpa only [nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using
      congrArg (fun r : ℚ => (r : ℍ)) (Rat.den_mul_eq_num q)
  rw [h]
  exact intCast_mem K q.num

end Conjectures.Goldbach
