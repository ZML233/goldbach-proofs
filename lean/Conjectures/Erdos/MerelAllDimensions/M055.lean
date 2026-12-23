import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M053

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Padic.Period.Tilt
section
open WittVector Ideal
open scoped Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {p} in
@[simp] theorem WittVector.frobenius_teichmuller {k : Type} [CommRing k] [CharP k p] (x : k) :
    frobenius (teichmuller p x) = teichmuller p x ^ p := by
  simp [frobenius_eq_map_frobenius, frobenius_def]
variable (O : Type) [CommRing O]
class IsClosedPerfectoid (p : semiOutParam ℕ) (O : Type) [CommRing O] : Prop
    extends IsPadicRing p O, Nontrivial O where
  exists_isRoot {f : O[X]} : f.Monic → 0 < f.natDegree → ∃ x, f.IsRoot x
  dvd_of_pow_dvd_pow {a b : O} (n : ℕ) [NeZero n] : a ^ n ∣ b ^ n → a ∣ b
section
variable [IsPadicRing p O] [Nontrivial O]
abbrev AInf : Type := WittVector p (PreTilt O p)
variable {O} {O' : Type} [CommRing O'] [IsPadicRing p O'] [Nontrivial O']
def PreTilt.map (f : O →+* O') : PreTilt O p →+* PreTilt O' p :=
  Perfection.map p (quotientMap _ f (by simp [span_le]))
abbrev AInf.map (f : O →+* O') : AInf p O →+* AInf p O' := WittVector.map (PreTilt.map p f)
variable {p}
section
namespace PreTilt
end PreTilt
open PreTilt
theorem PreTilt.ringHom_ext {k : Type} [CommRing k] [CharP k p] [PerfectRing k p]
    {j j' : k →+* PreTilt O p} (eq : ∀ x, (j x).untilt = (j' x).untilt) : j = j' :=
  Perfection.hom_ext p fun x ↦ show coeff 0 (j x) = coeff 0 (j' x) by
    simp only [← mk_untilt_eq_coeff_zero, eq]
theorem Perfection.coeffMonoidHom_zero_surjective {M : Type*} [CommMonoid M] {p : ℕ}
    (root : ∀ a : M, ∃ b, b ^ p = a) : Function.Surjective (Perfection.coeffMonoidHom M p 0) := by
  choose r hr using root
  exact fun a ↦ ⟨⟨(r^[·] a), fun n ↦ by simp only [Function.iterate_succ_apply', hr]⟩, rfl⟩
abbrev PreTilt.ofRoots : Perfection O p ≃* PreTilt O p := Perfection.quotientMulEquiv p _
theorem PreTilt.untilt_ofRoots (y : Perfection O p) : (ofRoots y).untilt = y.1 0 :=
  Perfection.teichmuller₀_mapMonoidHom_idealQuotientMk
@[simp] theorem PreTilt.untilt_map (f : O →+* O') (x : PreTilt O p) : (map p f x).untilt = f x.untilt := by
  obtain ⟨y, rfl⟩ := ofRoots.surjective x
  have image : map p f (ofRoots y) = ofRoots (Perfection.mapMonoidHom p f y) := rfl
  rw [image, untilt_ofRoots, untilt_ofRoots]
  rfl
theorem PreTilt.pow_eq_untilt (y : Perfection O p) (n : ℕ) : y.1 n ^ p ^ n = (ofRoots y).untilt :=
  (y.coeffMonoidHom_pow_p_pow_self n).trans (untilt_ofRoots y).symm
theorem PreTilt.coeff_pow_pow (x : PreTilt O p) (n : ℕ) :
    coeff n (x ^ p ^ n) = Ideal.Quotient.mk _ x.untilt := by
  rw [map_pow, mk_untilt_eq_coeff_zero]
  exact x.coeffMonoidHom_pow_p_pow_self n
end
theorem AInf.fontaineTheta_map (f : O →+* O') (a : AInf p O) :
    fontaineTheta O' p (map p f a) = f ((fontaineTheta O p) a) :=
  have comm : (fontaineTheta O' p).comp (map p f) = f.comp (fontaineTheta O p) :=
    WittVector.ringHom_ext (by simp [map_teichmuller])
  congr($comm a)
theorem AInf.bijective_pi_id : Function.Bijective (RingHom.pi fun _ : Unit ↦ map p (.id O)) := by
  rw [map, show PreTilt.map p (.id O) = .id _ from PreTilt.ringHom_ext (by simp)]
  exact (Equiv.funUnique ..).symm.bijective
end
variable {p O} {O' : Type} [CommRing O'] [IsClosedPerfectoid p O] [IsClosedPerfectoid p O']
namespace PreTilt
open Polynomial in
theorem untilt_surjective : Function.Surjective (untilt : PreTilt O p → O) := fun a ↦ by
  have root (a : O) : ∃ b, b ^ p = a := by
    simpa [sub_eq_zero] using IsClosedPerfectoid.exists_isRoot p
      (monic_X_pow_sub_C a (NeZero.ne p)) (by simp [NeZero.pos p])
  obtain ⟨y, rfl⟩ := Perfection.coeffMonoidHom_zero_surjective root a
  exact ⟨_, untilt_ofRoots y⟩
variable (O p) in
open Polynomial in
theorem exists_primitive : ∃ η : PreTilt O p, ∑ i ∈ .range p, η.untilt ^ i = 0 := by
  simpa [cyclotomic_prime, eval_finsetSum] using (untilt_surjective (p := p)).exists.1 <|
    IsClosedPerfectoid.exists_isRoot p (cyclotomic.monic p O)
      (by simp [natDegree_cyclotomic, NeZero.pos p])
theorem untilt_eq_zero_iff {x : PreTilt O p} : x.untilt = 0 ↔ x = 0 := by
  refine ⟨fun zero ↦ ?_, (· ▸ Perfection.teichmuller_zero)⟩
  obtain ⟨a, rfl⟩ := ofRoots.surjective x
  have term (n : ℕ) : a.1 n = 0 := zero_dvd_iff.1 <|
    IsClosedPerfectoid.dvd_of_pow_dvd_pow p (p ^ n) (by simp [pow_eq_untilt, zero])
  exact Perfection.ext fun n ↦ congrArg (Ideal.Quotient.mk _) (term n)
theorem dvd_of_untilt_dvd {x y : PreTilt O p} (regular : IsRegular x.untilt)
    (dvd : x.untilt ∣ y.untilt) : x ∣ y := by
  obtain ⟨a, rfl⟩ := ofRoots.surjective x
  obtain ⟨b, rfl⟩ := ofRoots.surjective y
  have term (n : ℕ) : a.1 n ∣ b.1 n :=
    IsClosedPerfectoid.dvd_of_pow_dvd_pow p (p ^ n) (by simpa only [pow_eq_untilt])
  choose c hc using term
  have root (n : ℕ) : c (n + 1) ^ p = c n := by
    apply ((IsRegular.pow_iff (NeZero.pos _)).1 ((pow_eq_untilt a n).symm.subst regular)).left
    beta_reduce
    rw [← hc, ← b.2, ← a.2, hc, mul_pow]
  exact map_dvd _ ⟨⟨c, root⟩, Perfection.extMonoid hc⟩
end PreTilt
namespace AInf
variable (p O) in
def unityRoot : PreTilt O p := (PreTilt.exists_primitive p O).choose
variable (p O) in
def fontaineTau : AInf p O := teichmuller p (unityRoot p O) - 1
variable (p O) in
def fontaineXi : AInf p O := ∑ i ∈ .range p, teichmuller p (unityRoot p O) ^ i
theorem xi_mul_tau : (fontaineXi p O) * (fontaineTau p O) = teichmuller p ((unityRoot p O) ^ p) - 1 := (geom_sum_mul ..).trans (by rw [map_pow])
@[simp] theorem frobenius_tau : frobenius (fontaineTau p O) = (fontaineXi p O) * (fontaineTau p O) := by
  rw [xi_mul_tau]
  simp [fontaineTau]
@[simp] theorem fontaineTheta_xi : (fontaineTheta O p) (fontaineXi p O) = 0 := by
  simpa [fontaineXi] using! (PreTilt.exists_primitive p O).choose_spec
@[simp] theorem untilt_unityRoot_pow : ((unityRoot p O)).untilt ^ p = 1 := by
  simpa [sub_eq_zero] using congr((fontaineTheta O p) $xi_mul_tau).symm
@[simp] theorem fontaineTheta_frobenius_xi : (fontaineTheta O p) (frobenius (fontaineXi p O)) = p := by simp [fontaineXi]
theorem fontaineTheta_surjective : Function.Surjective (fontaineTheta O p) :=
  PreTilt.untilt_surjective.forall.2 fun x ↦ ⟨_, fontaineTheta_teichmuller x⟩
theorem associated_untilt : Associated ((constantCoeff (fontaineXi p O))).untilt p := by
  obtain ⟨y, eq⟩ := (natCast_dvd_sub_iff (x := (fontaineXi p O)) (y := teichmuller p (constantCoeff (fontaineXi p O)))).2 rfl
  have value : ((constantCoeff (fontaineXi p O))).untilt = -(p * (fontaineTheta O p) y) := by simpa [neg_eq_iff_eq_neg] using congr((fontaineTheta O p) $eq)
  have image : p - ((constantCoeff (fontaineXi p O))).untilt ^ p = p * (fontaineTheta O p) (frobenius y) := by
    simpa [-constantCoeff_apply] using congr((fontaineTheta O p) (frobenius $eq))
  have near : ↑p ∣ 1 - (fontaineTheta O p) (frobenius y) := by
    rw [← (IsRegular.natCast p).left.dvd_cancel_left, mul_one_sub, ← image,
      sub_sub_cancel, value, ← sq]
    exact pow_dvd_pow_of_dvd_of_le (by simp) (Fact.out : p.Prime).two_le
  have power : ↑p ∣ (fontaineTheta O p) (frobenius y) - (fontaineTheta O p) y ^ p := by
    simpa using map_dvd (fontaineTheta O p) (isFrobeniusLift_frobenius y)
  have unit : IsUnit ((fontaineTheta O p) y ^ p) :=
    IsAdicComplete.isUnit_of_dvd_sub isUnit_one (by simpa using (near.add power).neg_right)
  exact value ▸ (associated_mul_unit_left _ _ ((isUnit_pow_iff (NeZero.ne p)).1 unit)).neg_left
theorem isRegular_untilt : IsRegular ((constantCoeff (fontaineXi p O))).untilt :=
  (IsRegular.natCast p).of_dvd associated_untilt.dvd
theorem isRegular_constantCoeff_xi : IsRegular (constantCoeff (fontaineXi p O)) := by
  simp only [← isLeftRegular_iff_isRegular, isLeftRegular_iff_right_eq_zero_of_mul,
    ← PreTilt.untilt_eq_zero_iff, map_mul]
  exact fun _ ↦ isRegular_untilt.left.mul_left_eq_zero_iff.1
open PreTilt
theorem coeff_eq_zero_iff {n : ℕ} {x : PreTilt O p} : coeff n x = 0 ↔ (constantCoeff (fontaineXi p O)) ^ p ^ n ∣ x := by
  let e := iterateFrobeniusEquiv (PreTilt O p) p n
  obtain ⟨y, rfl⟩ := e.surjective x
  refine .trans ?_ (map_dvd_iff e).symm
  rw [iterateFrobeniusEquiv_def, coeff_pow_pow, Quotient.eq_zero_iff_dvd,
    ← associated_untilt.dvd_iff_dvd_left]
  exact ⟨dvd_of_untilt_dvd isRegular_untilt, map_dvd _⟩
instance : IsAdicComplete (span {(constantCoeff (fontaineXi p O))}) (PreTilt O p) := by
  refine .of_pow_dvd (fun x dvd ↦ Perfection.ext fun n ↦ coeff_eq_zero_iff.2 (dvd _))
    fun a cauchy ↦ ?_
  have stable (n : ℕ) : coeff n (a (p ^ n)) = coeff n (a (p ^ (n + 1))) := by
    rw [← sub_eq_zero, ← map_sub, coeff_eq_zero_iff]
    exact cauchy _ _ (Nat.pow_le_pow_right (NeZero.pos p) n.le_succ)
  let y : PreTilt O p :=
    ⟨fun n ↦ coeff n (a (p ^ n)), fun n ↦ (coeff_pow_p ..).trans (stable n).symm⟩
  refine ⟨y, fun n ↦ ?_⟩
  have le : n ≤ p ^ n := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have near : (constantCoeff (fontaineXi p O)) ^ p ^ n ∣ a (p ^ n) - y := coeff_eq_zero_iff.1 (sub_self _)
  simpa using (cauchy _ _ le).add ((pow_dvd_pow _ le).trans near)
theorem exists_eq_xi_mul_add {a : AInf p O} (dvd : ↑p ∣ (fontaineTheta O p) a) : ∃ x z, a = (fontaineXi p O) * x + p * z := by
  rw [← Quotient.eq_zero_iff_dvd, mk_fontaineTheta, coeff_eq_zero_iff, pow_zero, pow_one] at dvd
  obtain ⟨x, hx : constantCoeff a = (constantCoeff (fontaineXi p O)) * constantCoeff x⟩ :=
    (constantCoeff_surjective p).exists.1 dvd
  obtain ⟨z, hz : a - (fontaineXi p O) * x = p * z⟩ := natCast_dvd_sub_iff.2 (hx.trans (mul_coeff_zero (fontaineXi p O) x).symm)
  exact ⟨x, z, eq_add_of_sub_eq' hz⟩
theorem fontaineTheta_eq_zero_iff {a : AInf p O} : (fontaineTheta O p) a = 0 ↔ (fontaineXi p O) ∣ a := by
  have step (a : AInf p O) (ha : (fontaineTheta O p) a = 0) : ∃ x z, (fontaineTheta O p) z = 0 ∧ a = (fontaineXi p O) * x + p * z := by
    obtain ⟨x, z, eq : a = (fontaineXi p O) * x + p * z⟩ := exists_eq_xi_mul_add (a := a) (by simp [ha])
    exact ⟨x, z, (IsRegular.natCast p).left (by simpa [ha] using congr((fontaineTheta O p) $eq).symm), eq⟩
  refine ⟨fun ha ↦ ?_, fun dvd ↦ by simpa using map_dvd (fontaineTheta O p) dvd⟩
  obtain ⟨x, rfl⟩ := (AddMonoidHom.mulLeft (fontaineXi p O)).mem_range_of_eq_add_mul step ha
  exact dvd_mul_right ..
theorem dvd_of_dvd_xi_pow_mul {k : ℕ} (a : AInf p O) : ↑p ∣ (fontaineXi p O) ^ k * a → ↑p ∣ a := by
  simpa only [natCast_dvd_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_mul, map_pow] using
    isLeftRegular_iff_right_eq_zero_of_mul.1 (isRegular_constantCoeff_xi.pow k).left _
theorem isRegular_xi : IsRegular (fontaineXi p O) :=
  isLeftRegular_iff_isRegular.1 <| IsHausdorff.injective_of_dvd_apply (f := AddMonoidHom.mulLeft (fontaineXi p O))
    (mul_left_comm (fontaineXi p O) p) (.natCast p) (pow_one (fontaineXi p O) ▸ dvd_of_dvd_xi_pow_mul)
instance : IsAdicComplete (span {(fontaineXi p O)}) (AInf p O) :=
  .of_reduction (constantCoeff_surjective p)
    (fun _ ↦ natCast_dvd_iff_coeff_zero_eq_zero.symm) isRegular_xi
theorem ker_fontaineTheta : RingHom.ker (fontaineTheta O p) = span {(fontaineXi p O)} :=
  Ideal.ext fun _ ↦ fontaineTheta_eq_zero_iff.trans mem_span_singleton.symm
instance : IsAdicComplete (RingHom.ker (fontaineTheta O p)) (AInf p O) := by
  rw [ker_fontaineTheta]
  infer_instance
instance : IsLocalHom (fontaineTheta O p) :=
  (RingHom.isLocalHom_iff_ker_le_jacobson fontaineTheta_surjective).2 (IsAdicComplete.le_jacobson _)
theorem isUnit_of_fontaineTheta_frobenius_eq_one {w : AInf p O} (one : (fontaineTheta O p) (frobenius w) = 1) :
    IsUnit w :=
  (isUnit_map_iff (frobeniusEquiv p _) w).1 (isUnit_of_map_unit (fontaineTheta O p) _ (by simp [one]))
theorem associated_xi {ζ : AInf p O} (zero : (fontaineTheta O p) ζ = 0) (value : (fontaineTheta O p) (frobenius ζ) = p) :
    Associated (fontaineXi p O) ζ := by
  obtain ⟨w, rfl⟩ := fontaineTheta_eq_zero_iff.1 zero
  have one : (fontaineTheta O p) (frobenius w) = 1 := (IsRegular.natCast p).left (by simpa using value)
  exact associated_mul_unit_right _ _ (isUnit_of_fontaineTheta_frobenius_eq_one one)
theorem associated_map_xi (f : O →+* O') : Associated (fontaineXi p O') (map p f (fontaineXi p O)) :=
  associated_xi (by simp [fontaineTheta_map]) (by simp [frobenius_map, fontaineTheta_map])
end AInf
section
namespace PreTilt
end PreTilt
open PreTilt
instance {C : Type} [Field C] [IsAlgClosed C] {V : ValuationSubring C} [IsPadicRing p V] :
    IsClosedPerfectoid p V where
  exists_isRoot monic pos := (V.splits_of_monic monic).exists_eval_eq_zero
    (Polynomial.natDegree_pos_iff_degree_pos.1 pos).ne'
  dvd_of_pow_dvd_pow n := (IsIntegrallyClosed.pow_dvd_pow_iff (NeZero.ne n)).1
variable [IsDomain O]
instance : IsDomain (PreTilt O p) :=
  have := CharP.nontrivial_of_char_ne_one (R := PreTilt O p) (Fact.out : p.Prime).ne_one
  have : NoZeroDivisors (PreTilt O p) := ⟨by simp [← untilt_eq_zero_iff]⟩
  NoZeroDivisors.to_isDomain _
variable [ValuationRing O]
instance : ValuationRing (PreTilt O p) :=
  have reflects {x y : PreTilt O p} (dvd : x.untilt ∣ y.untilt) : x ∣ y := by
    by_cases zero : x.untilt = 0
    · simp_all [untilt_eq_zero_iff]
    · exact dvd_of_untilt_dvd (.of_ne_zero zero) dvd
  ValuationRing.iff_dvd_total.2 ⟨fun _ _ ↦ (ValuationRing.dvd_total ..).imp reflects reflects⟩
open Polynomial
theorem IsAlgClosed.fractionRing_of_exists_isRoot {R : Type} [CommRing R] [IsDomain R]
    (root : ∀ {f : R[X]}, f.Monic → Irreducible f → ∃ x, f.IsRoot x) :
    IsAlgClosed (FractionRing R) := by
  let Ω := AlgebraicClosure (FractionRing R)
  have injective : Function.Injective (algebraMap R Ω) := FaithfulSMul.algebraMap_injective ..
  have : IsIntegrallyClosedIn R Ω := isIntegrallyClosedIn_iff.2 ⟨injective, fun integral ↦
    have irreducible := minpoly.irreducible integral
    have ⟨_, zero⟩ := root (minpoly.monic integral) irreducible
    minpoly.mem_range_of_degree_eq_one R _ (degree_eq_one_of_irreducible_of_root irreducible zero)⟩
  have : Algebra.IsAlgebraic R Ω :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing R)).2 inferInstance
  have : IsFractionRing R Ω := IsIntegralClosure.isFractionRing_of_algebraic R R
    fun _ ↦ (map_eq_zero_iff _ injective).1
  exact .of_ringEquiv Ω _ (FractionRing.algEquiv R Ω).symm.toRingEquiv
theorem ValuationRing.exists_isRoot_of_separable {R : Type} [CommRing R] [IsDomain R]
    [ValuationRing R] {π : R} [IsAdicComplete (span {π}) R] {f : R[X]}
    (separable : (f.map (algebraMap R (FractionRing R))).Separable)
    (roots : ∀ n : ℕ, ∃ x, π ^ n ∣ f.eval x) : ∃ x, f.IsRoot x := by
  obtain ⟨d, ne, u, v, bezout⟩ : ∃ d ≠ 0, ∃ u v, u * f + v * f.derivative = C d :=
    exists_mul_add_mul_eq_C_of_isCoprime (by simpa [separable_def] using separable)
  obtain ⟨n, not_dvd⟩ : ∃ n : ℕ, ¬π ^ n ∣ d :=
    not_forall.1 (mt IsHausdorff.eq_zero_of_forall_pow_dvd ne)
  obtain ⟨x, c, value⟩ := roots (n * 2 + 1)
  rw [pow_succ, pow_mul, mul_assoc] at value
  have slope : f.derivative.eval x ∣ π ^ n := by
    refine (ValuationRing.dvd_total ..).resolve_right fun dvd ↦ not_dvd ?_
    rw [← eval_C (a := d) (x := x), ← bezout]
    simp [value, sq, mul_assoc, dvd, dvd_add, dvd_mul_of_dvd_right]
  obtain ⟨ε, -, root⟩ :=
    f.exists_isRoot_add (span {π}) (mem_span_singleton.2 (dvd_mul_right π c)) slope value
  exact ⟨_, root⟩
omit [IsDomain O] [ValuationRing O] in
theorem PreTilt.exists_pow_dvd_eval {f : (PreTilt O p)[X]} (monic : f.Monic) (pos : 0 < f.natDegree)
    (n : ℕ) : ∃ x, constantCoeff (AInf.fontaineXi p O) ^ n ∣ f.eval x := by
  obtain ⟨g, lifts, degree, monic'⟩ := lifts_and_natDegree_eq_and_monic
    (map_surjective _ Ideal.Quotient.mk_surjective _) (monic.map (coeff n))
  obtain ⟨t, root⟩ := (untilt_surjective (p := p)).exists.1 <|
    IsClosedPerfectoid.exists_isRoot p monic' (by simpa [degree, monic])
  refine ⟨t ^ p ^ n, (pow_dvd_pow _ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le).trans ?_⟩
  rw [← AInf.coeff_eq_zero_iff, ← eval_map_apply, ← lifts, coeff_pow_pow]
  exact root.map _
instance : IsAlgClosed (FractionRing (PreTilt O p)) := by
  refine .fractionRing_of_exists_isRoot fun {f} monic irreducible ↦ ?_
  let K := FractionRing (PreTilt O p)
  have := PerfectRing.toPerfectField K p
  have separable : (f.map (algebraMap _ K)).Separable :=
    PerfectField.separable_of_irreducible
      (monic.irreducible_iff_irreducible_map_fraction_map.1 irreducible)
  exact ValuationRing.exists_isRoot_of_separable separable
    (exists_pow_dvd_eval monic (monic.natDegree_pos.2 irreducible.ne_one))
end
section Pi
variable {ι : Type} [Nonempty ι] {R : ι → Type} [∀ i, CommRing (R i)]
  [∀ i, IsClosedPerfectoid p (R i)]
instance : IsClosedPerfectoid p (∀ i, R i) where
  toNontrivial := Pi.nontrivial_at (Classical.arbitrary ι)
  exists_isRoot {f} monic pos := by
    choose x hx using fun i ↦ IsClosedPerfectoid.exists_isRoot p (monic.map (Pi.evalRingHom R i))
      (by rwa [monic.natDegree_map])
    exact ⟨x, funext fun i ↦ (Polynomial.eval_map_apply (Pi.evalRingHom R i) x).symm.trans (hx i)⟩
  dvd_of_pow_dvd_pow n _ dvd :=
    pi_dvd_iff.2 fun i ↦ IsClosedPerfectoid.dvd_of_pow_dvd_pow p n (pi_dvd_iff.1 dvd i)
theorem PreTilt.pi_bijective :
    Function.Bijective fun (x : PreTilt (∀ i, R i) p) i ↦ map p (Pi.evalRingHom R i) x :=
  let swap : Perfection (∀ i, R i) p ≃ ∀ i, Perfection (R i) p :=
    { toFun y i := ⟨(y.1 · i), fun n ↦ (have eqStep1 := y.2 n; congr(($eqStep1) i))⟩
      invFun y := ⟨fun n i ↦ (y i).1 n, fun n ↦ funext fun i ↦ (y i).2 n⟩ }
  (Function.Bijective.of_comp_iff _ ofRoots.bijective).1
    (swap.trans (.piCongrRight fun _ ↦ ofRoots.toEquiv)).bijective
theorem AInf.pi_bijective :
    Function.Bijective (RingHom.pi fun i ↦ AInf.map p (Pi.evalRingHom R i)) := by
  refine ⟨fun a b eq ↦ WittVector.ext fun n ↦
    PreTilt.pi_bijective.1 (funext fun i ↦ congr(($eq i).coeff n)), fun a ↦ ?_⟩
  choose x hx using fun n ↦ PreTilt.pi_bijective.2 fun i ↦ (a i).coeff n
  exact ⟨mk p x, funext fun i ↦ WittVector.ext fun n ↦ (have eqStep1 := hx n; congr(($eqStep1) i))⟩
end Pi
end
end

-- Lib.Padic.Place.Basic
section
open IsLocalRing
noncomputable section
theorem NormedField.isPadic (p : ℕ) [Fact p.Prime] {F : Type*} [NormedField F]
    [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] : (toAbsoluteValue F).IsPadic p where
  prime := Fact.out
  isNonarchimedean := IsUltrametricDist.isNonarchimedean_norm
  apply_prime := by simpa using! norm_algebraMap' F (p : ℚ_[p])
namespace PadicComplex
variable {p : ℕ} [Fact p.Prime]
theorem denseRange_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (ι : K →+* ℂ_[p]) : DenseRange ι := by
  have closed := ι.fieldRange.isClosed_topologicalClosure
  have padic_mem (a : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] a ∈ ι.fieldRange.topologicalClosure :=
    (Padic.denseRange_ratCast p).induction_on a (closed.preimage (continuous_algebraMap _ _))
      fun q ↦ by simp
  let C : IntermediateField ℚ_[p] ℂ_[p] := Subfield.toIntermediateField _ padic_mem
  let : Algebra K C := (ι.codRestrict C fun x ↦ subset_closure ⟨x, rfl⟩).toAlgebra
  have dense : DenseRange (algebraMap K C) := by
    rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
    rfl
  have : CompleteSpace C := closed.completeSpace_coe
  have : IsAlgClosed C := by
    exact IsAlgClosed.of_denseRange (K := K) (L := C) dense
  have algebraic_mem (a : PadicAlgCl p) : (a : ℂ_[p]) ∈ C := by
    have integral : IsIntegral ℚ_[p] (a : ℂ_[p]) := (Algebra.IsIntegral.isIntegral a).algebraMap
    exact integral.mem_intermediateField_of_minpoly_splits (IsAlgClosed.splits _)
  exact fun z ↦ UniformSpace.Completion.denseRange_coe.induction_on z closed algebraic_mem
variable (p) in
open Cardinal in
theorem cardinalMk_eq : #ℂ_[p] = 𝔠 := by
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  have := (denseRange_of_isAlgClosed ι.toRingHom).separableSpace'
  obtain ⟨_, -, onto⟩ := PolishSpace.exists_nat_nat_continuous_surjective ℂ_[p]
  exact ((mk_le_of_surjective onto).trans (by simp)).antisymm
    (continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p])
end PadicComplex
abbrev PadicPlace (p : ℕ) [Fact p.Prime] : Type := ℂ ≃+* ℂ_[p]
section
namespace PadicPlace
end PadicPlace
open PadicPlace
variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p)
def PadicPlace.abs : AbsoluteValue ℂ ℝ :=
  (NormedField.toAbsoluteValue ℂ_[p]).comp (f := v.toRingHom) v.injective
def PadicPlace.ofPadic : ℚ_[p] →+* ℂ := v.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p])
theorem PadicPlace.abs_apply (a : ℂ) : v.abs a = ‖v a‖ := rfl
variable {v} in
theorem PadicPlace.apply_ofPadic (a : ℚ_[p]) : v (v.ofPadic a) = algebraMap ℚ_[p] ℂ_[p] a :=
  v.apply_symm_apply _
variable {v} in
theorem PadicPlace.abs_ofPadic (a : ℚ_[p]) : v.abs (v.ofPadic a) = ‖a‖ := by
  rw [abs_apply, apply_ofPadic, norm_algebraMap']
theorem PadicPlace.isPadic_abs : v.abs.IsPadic p := (NormedField.isPadic p).comp _
variable {v} in
theorem PadicPlace.apply_eq_ofPadic {w : PadicPlace p} {K : Type*} [Field K] {φ ι : K →+* ℂ}
    (same : ∀ a, v.abs (φ a) = w.abs (ι a)) {a : K} {t : ℚ_[p]} (eq : w.ofPadic t = ι a) :
    φ a = v.ofPadic t := by
  by_contra ne
  obtain ⟨x, close⟩ := Padic.rat_dense p t (v.abs.pos (sub_ne_zero.2 ne))
  have image : v.abs (φ a - x) = ‖t - x‖ := by simpa [← w.abs_ofPadic, eq] using same (a - x)
  have near : v.abs (v.ofPadic t - x) = ‖t - x‖ := by simp [← v.abs_ofPadic]
  simpa using v.isPadic_abs.isNonarchimedean.abs_sub_lt (image.trans_lt close) (near.trans_lt close)
variable {v} in
theorem PadicPlace.apply_ofPadic_of_isometry {w : PadicPlace p} {τ : ℂ ≃+* ℂ}
    (isometry : ∀ a, v.abs (τ a) = w.abs a) (a : ℚ_[p]) : τ (w.ofPadic a) = v.ofPadic a :=
  apply_eq_ofPadic (φ := τ.toRingHom) (ι := .id ℂ) isometry rfl
theorem PadicPlace.apply_eq_of_mem_range_ofPadic {K F : Type*} [Field K] [Algebra K ℂ] [FunLike F K ℂ]
    [RingHomClass F K ℂ] {φ : F} (isometry : ∀ a, v.abs (φ a) = v.abs (algebraMap K ℂ a)) {z : K}
    (mem : algebraMap K ℂ z ∈ v.ofPadic.range) : φ z = algebraMap K ℂ z :=
  mem.elim fun _ eq ↦ (apply_eq_ofPadic (φ := (φ : K →+* ℂ)) isometry eq).trans eq
abbrev PadicPlace.valuation : Valuation ℂ NNReal := v.abs.toValuation v.isPadic_abs.isNonarchimedean
instance : Fact (IsNonarchimedean v.abs) := ⟨v.isPadic_abs.isNonarchimedean⟩
def PadicPlace.ring : ValuationSubring ℂ := v.abs.valuationSubring v.isPadic_abs.isNonarchimedean
theorem PadicPlace.mem_ring_iff {a : ℂ} : a ∈ v.ring ↔ v.abs a ≤ 1 := .rfl
def PadicPlace.padicInt : Subring ℂ := v.ring.toSubring ⊓ v.ofPadic.range
variable {v} in
theorem PadicPlace.padicInt_le_range : v.padicInt ≤ v.ofPadic.range := inf_le_right
variable {v} in
theorem PadicPlace.mem_padicInt_iff {a} : a ∈ v.padicInt ↔ ∃ c : ℤ_[p], v.ofPadic c = a := by
  constructor
  · rintro ⟨integral, c, rfl⟩
    exact ⟨⟨c, (abs_ofPadic c).ge.trans integral⟩, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨(abs_ofPadic _).trans_le c.2, c, rfl⟩
theorem PadicPlace.inv_natCast_mem_iff {N : ℕ} (ne : N ≠ 0) : (N : ℂ)⁻¹ ∈ v.ring ↔ ¬ p ∣ N := by
  simp [mem_ring_iff, ← v.abs_ofPadic, inv_le_one₀, ne, ← Padic.norm_natCast_lt_one_iff]
variable {v} in
theorem PadicPlace.ring_valuation_le_iff {a b : ℂ} :
    v.ring.valuation a ≤ v.ring.valuation b ↔ v.abs a ≤ v.abs b :=
  AbsoluteValue.valuation_le_valuation_iff
variable {v} in
theorem PadicPlace.ring_valuation_eq_iff {a b : ℂ} :
    v.ring.valuation a = v.ring.valuation b ↔ v.abs a = v.abs b :=
  AbsoluteValue.valuation_eq_valuation_iff
variable {v} in
theorem PadicPlace.ring_valuation_lt_one_iff {a : ℂ} : v.ring.valuation a < 1 ↔ v.abs a < 1 :=
  AbsoluteValue.valuation_lt_one_iff
theorem PadicPlace.valuation_natCast_lt_one : v.ring.valuation p < 1 :=
  ring_valuation_lt_one_iff.2 v.isPadic_abs.apply_prime_lt_one
abbrev PadicPlace.Residue : Type := ResidueField v.ring
variable {v} in
theorem PadicPlace.residue_eq_residue_iff {a b : v.ring} :
    residue v.ring a = residue v.ring b ↔ v.abs (a - b) < 1 :=
  v.ring.residue_eq_iff_valuation_sub_lt_one.trans ring_valuation_lt_one_iff
instance : CharP v.Residue p :=
  v.ring.charP_residueField Fact.out v.valuation_natCast_lt_one
instance : Nonempty (PadicPlace p) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (by simpa using Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans (PadicComplex.cardinalMk_eq p).symm))
variable (p) in
def PadicPlace.chosen : PadicPlace p := Classical.ofNonempty
open NumberField in
theorem PadicPlace.exists_liesOver {K : Type*} [Field K] [NumberField K] [Algebra K ℂ]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ v : PadicPlace 𝔭.p, v.abs.LiesOver (Place.finite 𝔭).abs := by
  let v := chosen 𝔭.p
  obtain ⟨e, abs_eq⟩ := (Place.isPadic_abs_finite 𝔭).exists_ringHom_apply_eq v.isPadic_abs
  obtain ⟨σ, rfl⟩ := Complex.surjective_comp (algebraMap K ℂ) e
  exact ⟨σ.trans v, ⟨AbsoluteValue.ext abs_eq⟩⟩
theorem PadicPlace.abs_le_one_of_isIntegral {a : ℂ} (ha : IsIntegral ℤ a) : v.abs a ≤ 1 :=
  v.valuation.le_one_of_isIntegral ha
theorem PadicPlace.abs_le_inv_of_isIntegral {N : ℕ} {a : ℂ} (pos : 0 < N) (ha : IsIntegral ℤ (N * a)) :
    v.abs a ≤ (v.abs N)⁻¹ := by
  simpa [← le_inv_mul_iff₀, pos.ne'] using v.abs_le_one_of_isIntegral ha
theorem PadicPlace.natCast_dvd_of_forall_abs_le {B : ℕ} {r : ℤ}
    (le : ∀ (l : ℕ) [Fact l.Prime], l ∣ B → ∃ v : PadicPlace l, v.abs r ≤ v.abs B) :
    (B : ℤ) ∣ r := by
  refine Int.natCast_dvd.2 ((Nat.dvd_iff_prime_pow_dvd_dvd ..).2 fun l k prime dvd ↦ ?_)
  obtain rfl | pos := k.eq_zero_or_pos
  · simp
  have := Fact.mk prime
  obtain ⟨v, le⟩ := le l ((dvd_pow_self l pos.ne').trans dvd)
  rw [← Int.natCast_dvd, Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd]
  calc ‖(r : ℚ_[l])‖ ≤ ‖((B : ℤ) : ℚ_[l])‖ := by simpa [← v.abs_ofPadic] using le
    _ ≤ _ := (Padic.norm_int_le_pow_iff_dvd ..).2 (mod_cast dvd)
abbrev PadicPlace.IsFrobeniusPow (f : ℕ) (σ : ℂ ≃+* ℂ) : Prop := v.ring.IsFrobenius (p ^ f) σ
namespace PadicPlace.IsFrobeniusPow
variable {v} {f : ℕ} {σ : ℂ ≃+* ℂ}
theorem abs_sub_lt (hσ : v.IsFrobeniusPow f σ) (a : ℂ) (ha : v.abs a ≤ 1) :
    v.abs (σ a - a ^ p ^ f) < 1 :=
  ring_valuation_lt_one_iff.1 (hσ a ha)
theorem abs_map (hσ : v.IsFrobeniusPow f σ) (a : ℂ) : v.abs (σ a) = v.abs a :=
  v.isPadic_abs.apply_map_eq v.isPadic_abs σ.toRingHom (hσ.smul_mem_iff · |>.2) a
def ringHom (hσ : v.IsFrobeniusPow f σ) : v.ring →+* v.ring :=
  σ.toRingHom.restrict _ _ fun a ha ↦ (hσ.abs_map a).trans_le ha
theorem residue_ringHom (hσ : v.IsFrobeniusPow f σ) (a : v.ring) :
    residue _ (hσ.ringHom a) = residue _ a ^ p ^ f := by
  simpa [← map_pow, residue_eq_residue_iff] using! hσ.abs_sub_lt a a.2
theorem pow (hσ : v.IsFrobeniusPow f σ) (m : ℕ) : v.IsFrobeniusPow (f * m) (σ ^ m) := by
  simpa only [IsFrobeniusPow, pow_mul] using ValuationSubring.IsFrobenius.pow hσ m
theorem mem_inertia (hσ : v.IsFrobeniusPow 0 σ) : σ ∈ v.ring.inertia (ℂ ≃+* ℂ) :=
  ValuationSubring.isFrobenius_one_iff.1 hσ
theorem apply_rootOfUnity (hσ : v.IsFrobeniusPow f σ) {n : ℕ} {ζ : ℂ} (not_dvd : ¬ p ∣ n)
    (root : ζ ^ n = 1) : σ ζ = ζ ^ p ^ f :=
  v.valuation.apply_eq_pow_of_pow hσ.abs_sub_lt
    (NNReal.eq (v.isPadic_abs.apply_natCast_eq_one_iff.2 not_dvd)) (by simp [root]) (by simp [root])
end PadicPlace.IsFrobeniusPow
omit [Fact p.Prime] in
open NormedField in
theorem AbsoluteValue.IsPadic.exists_isometry_comp_eq {E Ω K L : Type*} [Field E] [Field Ω]
    [Algebra E Ω] [Algebra.IsAlgebraic E Ω] [NormedField K] [NormedField L] [CompleteSpace L]
    [IsAlgClosed L] (hK : (toAbsoluteValue K).IsPadic p) (hL : (toAbsoluteValue L).IsPadic p)
    {f : Ω →+* K} (dense : DenseRange f) (g : E →+* L)
    (same : ∀ a, ‖f (algebraMap E Ω a)‖ = ‖g a‖) :
    ∃ τ : K →+* L, (∀ a, ‖τ a‖ = ‖a‖) ∧ ∀ a, τ (f (algebraMap E Ω a)) = g a := by
  let := g.toAlgebra
  obtain ⟨χ, norm_eq : ∀ x, ‖χ x‖ = ‖f x‖⟩ := (hK.comp f).exists_algHom_apply_eq E hL same
  let := induced Ω K f f.injective
  have inducing : IsUniformInducing f := ⟨rfl⟩
  have uniform := (AddMonoidHomClass.isometry_of_norm χ norm_eq).uniformContinuous
  let τ := IsDenseInducing.extendRingHom (f := χ.toRingHom) inducing dense uniform
  have τ_apply (x) : τ (f x) = χ x := uniformly_extend_of_ind inducing dense uniform x
  have continuous : Continuous τ :=
    (uniformContinuous_uniformly_extend inducing dense uniform).continuous
  exact ⟨τ, fun a ↦ dense.induction_on a (isClosed_eq continuous.norm continuous_norm)
    (by simp [τ_apply, norm_eq]), fun a ↦ (τ_apply _).trans (χ.commutes a)⟩
open PadicComplex NormedField in
theorem PadicPlace.exists_isometry_comp_eq {w : PadicPlace p} {K : Type*} [Field K] (ι ι' : K →+* ℂ)
    (same : ∀ x, v.abs (ι' x) = w.abs (ι x)) :
    ∃ τ : ℂ ≃+* ℂ, (∀ a, v.abs (τ a) = w.abs a) ∧ ∀ x, τ (ι x) = ι' x := by
  obtain ⟨ψ, rfl⟩ := IsAlgClosed.exists_comp_eq_of_injective (AlgebraicClosure K) ι.injective
  obtain ⟨ρ, norm_ρ, ρ_apply⟩ := (isPadic p).exists_isometry_comp_eq (isPadic p)
    (denseRange_of_isAlgClosed (w.toRingHom.comp ψ)) (v.toRingHom.comp ι')
    fun x ↦ (same x).symm
  have onto (a : ℂ_[p]) : a ∈ Set.range ρ :=
    (denseRange_of_isAlgClosed ρ).induction_on a
      (AddMonoidHomClass.isometry_of_norm ρ norm_ρ).isClosedEmbedding.isClosed_range
      Set.mem_range_self
  exact ⟨(w.trans (.ofBijective ρ ⟨ρ.injective, onto⟩)).trans v.symm,
    fun a ↦ by simpa [abs_apply] using! norm_ρ _, fun x ↦ v.symm_apply_eq.2 (ρ_apply x)⟩
theorem PadicPlace.exists_abs_sub_lt_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (a : ℂ)
    {r : ℝ} (pos : 0 < r) : ∃ x, v.abs (a - ι x) < r := by
  simpa [abs_apply, dist_eq_norm] using (PadicComplex.denseRange_of_isAlgClosed
    (v.toRingHom.comp ι)).exists_dist_lt (v a) pos
theorem PadicPlace.exists_isIntegral_abs_sub_lt (a : ℂ) {r : ℝ} (pos : 0 < r) :
    ∃ y, IsIntegral ℚ y ∧ v.abs (a - y) < r := by
  have := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  obtain ⟨⟨y, algebraic⟩, close⟩ :=
    v.exists_abs_sub_lt_of_isAlgClosed (algebraMap (algebraicClosure ℚ ℂ) ℂ) a pos
  exact ⟨y, algebraic, close⟩
theorem PadicPlace.exists_isFrobeniusPow_apply_eq {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    (ι ι' : L →ₐ[K] ℂ) {f : ℕ}
    (congruent : ∀ x, v.abs (ι x) ≤ 1 → v.abs (ι' x - ι x ^ p ^ f) < 1) :
    ∃ τ : Gal(ℂ/K), v.IsFrobeniusPow f τ.toRingEquiv ∧ ∀ x, τ (ι x) = ι' x := by
  have ultrametric := v.isPadic_abs.isNonarchimedean
  let O := v.ring
  have := ι.toRingHom.charZero
  let Ω := AlgebraicClosure L
  obtain ⟨ψ, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := Ω) ι
  obtain ⟨φ₀, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := Ω) ι'
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(Ω/L), ∀ x, ψ x ∈ O → O.valuation (φ₀ (σ x) - ψ x ^ p ^ f) < 1 :=
    O.exists_valuation_smul_sub_pow_lt_one (AlgEquiv.isLocallyConstant_smul L)
      (fun _ _ ↦ add_pow_char_pow ..) φ₀.toRingHom ψ.toRingHom fun (x : L) mem ↦
        ring_valuation_lt_one_iff.2 (congruent x mem)
  let φ := φ₀.comp (σ.toAlgHom.restrictScalars K)
  have same : ∀ x, v.abs (φ x) = v.abs (ψ x) :=
    v.isPadic_abs.apply_map_eq (v.isPadic_abs.comp ψ.toRingHom) φ.toRingHom
      (O.map_mem_iff_of_valuation_sub_pow_lt_one (NeZero.ne _) hσ · |>.2)
  obtain ⟨τ, abs_τ, τ_apply : ∀ x, τ (ψ x) = φ x⟩ :=
    v.exists_isometry_comp_eq ψ.toRingHom φ.toRingHom same
  have linear (c : K) : τ (algebraMap K ℂ c) = algebraMap K ℂ c := by
    simpa only [AlgHom.commutes] using τ_apply (algebraMap K Ω c)
  refine ⟨.ofRingEquiv linear, fun a ha ↦ ring_valuation_lt_one_iff.2 ?_,
    fun x ↦ by simpa [φ] using! τ_apply (algebraMap L Ω x)⟩
  show v.abs (τ a - a ^ p ^ f) < 1
  obtain ⟨x, close : v.abs (a - ψ x) < 1⟩ :=
    v.exists_abs_sub_lt_of_isAlgClosed ψ.toRingHom a one_pos
  have x_le : v.abs (ψ x) ≤ 1 := by simpa using ultrametric.abs_sub_le ha close.le
  have τ_close : v.abs (τ a - φ x) < 1 := by rwa [← τ_apply, ← map_sub, abs_τ]
  have φ_close : v.abs (φ x - ψ x ^ p ^ f) < 1 := ring_valuation_lt_one_iff.1 (hσ x x_le)
  have pow_close : v.abs (a ^ p ^ f - ψ x ^ p ^ f) < 1 :=
    v.valuation.map_pow_sub_pow_lt close x_le _
  simpa using ultrametric.abs_sub_lt (ultrametric.abs_add_lt τ_close φ_close) pow_close
variable {v} in
theorem PadicPlace.abs_pow_sub_lt_one {a} (padic : a ∈ v.padicInt) : v.abs (a ^ p - a) < 1 := by
  obtain ⟨c, rfl⟩ := mem_padicInt_iff.1 padic
  have mem_ker : c ^ p - c ∈ RingHom.ker PadicInt.toZMod := by simp
  rw [PadicInt.ker_toZMod, mem_maximalIdeal, PadicInt.mem_nonunits] at mem_ker
  rwa [← map_pow, ← map_sub, abs_ofPadic]
theorem PadicPlace.exists_isFrobenius : ∃ φ, v.IsFrobeniusPow 1 φ := by
  let ι := v.ofPadic.toRatAlgHom
  obtain ⟨φ, frobenius, -⟩ := v.exists_isFrobeniusPow_apply_eq ι ι (f := 1) fun a le_one ↦ by
    simpa [v.abs.map_sub] using! abs_pow_sub_lt_one ⟨le_one, a, rfl⟩
  exact ⟨_, frobenius⟩
end
end
end

-- Lib.ClassField.RayClass
section
open IsDedekindDomain Ideal Module
open scoped nonZeroDivisors
namespace NumberField
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
theorem valuation_lt_one_of_mem_primesDividing {m : ℕ} {v} (hv : v ∈ primesDividing K m) :
    v.valuation K m < 1 :=
  (v.valuation_lt_one_iff_mem (K := K) m).2 (v.natCast_mem_iff.2 hv)
variable {K} in
theorem notMem_primesDividing_iff {m : ℕ} {v : HeightOneSpectrum (𝓞 K)} :
    v ∉ primesDividing K m ↔ (absNorm v.asIdeal).Coprime m := by
  rw [← pow_inertiaDeg v.p, Nat.coprime_pow_left_iff (v.asIdeal.inertiaDeg_pos ℤ)]
  exact v.prime_p.coprime_iff_not_dvd.symm
variable {K} in
abbrev primesLyingOver (S : Set (HeightOneSpectrum (𝓞 K))) : Set (HeightOneSpectrum (𝓞 L)) :=
  {w | w.under (𝓞 K) ∈ S}
section Congruent
variable {K} (S : Set (HeightOneSpectrum (𝓞 K)))
def congruentOne (c : ℕ) : AddSubgroup (Additive Kˣ) where
  carrier := {x | ∀ v ∈ S, x.toMul ∈ (v.valuation K).higherUnits (v.valuation K c)}
  zero_mem' _ _ := one_mem _; add_mem' hx hy v hv := mul_mem (hx v hv) (hy v hv)
  neg_mem' hx v hv := inv_mem (hx v hv)
variable {c r : ℕ}
theorem congruentOne_mono {S T : Set (HeightOneSpectrum (𝓞 K))} (subset : S ⊆ T) (dvd : c ∣ r) :
    congruentOne T r ≤ congruentOne S c := fun _ hx v hv =>
  ⟨(hx v (subset hv)).1, (hx v (subset hv)).2.trans (Valuation.map_natCast_le_of_dvd _ dvd)⟩
theorem mem_congruentOne {S} (subset : S ⊆ primesDividing K c) {x : Additive Kˣ} :
    x ∈ congruentOne S c ↔ ∀ v ∈ S, v.valuation K (x.toMul - 1) ≤ v.valuation K c :=
  forall₂_congr fun v hv =>
    (v.valuation K).mem_higherUnits (valuation_lt_one_of_mem_primesDividing K (subset hv))
theorem relIndex_congruentOne_mem_Icc_card {A : AddSubgroup (Additive Kˣ)} {X : Type*} [Finite X]
    (unit : ∀ (x : A) (v : S), v.1.valuation K x.1.toMul = 1) (f : A → X)
    (congruent : ∀ x y, f x = f y →
      ∀ v : S, v.1.valuation K (x.1.toMul - y.1.toMul) ≤ v.1.valuation K c) :
    (congruentOne S c).relIndex A ∈ Set.Icc 1 (Nat.card X) :=
  AddSubgroup.index_mem_Icc_of_fibers f fun x y same v hv => by
    simp [Valuation.higherUnits, unit _ ⟨v, hv⟩, inv_mul_eq_div, div_sub_one,
      congruent x y same ⟨v, hv⟩]
theorem relIndex_congruentOne_mul_mem_Icc_pow_finrank (c : ℕ) (hr : r ≠ 0) :
    (congruentOne S (c * r)).relIndex (congruentOne S c) ∈ Set.Icc 1 (r ^ finrank ℚ K) := by
  let 𝔞 : AddSubgroup K := ⨅ v : S, (v.1.valuation K).leAddSubgroup (v.1.valuation K c)
  have rank_le : Module.rank ℤ 𝔞 ≤ finrank ℚ K := by
    rw [finrank_eq_rank, IsFractionRing.rank_right_eq ℤ ℚ K]
    exact 𝔞.toIntSubmodule.rank_le
  let multiples := (nsmulAddMonoidHom (α := 𝔞) r).range
  obtain ⟨pos, index_le⟩ : multiples.index ∈ Set.Icc 1 (r ^ finrank ℚ K) :=
    AddSubgroup.index_range_nsmul_mem_Icc rank_le hr
  have : multiples.FiniteIndex := ⟨Nat.one_le_iff_ne_zero.1 pos⟩
  let invariant (x : congruentOne S c) : 𝔞 ⧸ multiples :=
    (⟨x.1.toMul - 1, AddSubgroup.mem_iInf.2 fun v => (x.2 v v.2).2⟩ : 𝔞)
  refine Set.Icc_subset_Icc_right index_le <|
    relIndex_congruentOne_mem_Icc_card S (fun x v => (x.2 v v.2).1) invariant fun x y eq v => ?_
  obtain ⟨z, hz⟩ := QuotientAddGroup.eq_iff_sub_mem.1 eq
  have sub_eq : (x.1.toMul - y.1.toMul : K) = z * r := by
    simpa [mul_comm] using congr(($hz : K)).symm
  have z_le : v.1.valuation K z ≤ v.1.valuation K c := AddSubgroup.mem_iInf.1 z.2 v
  grw [sub_eq, Nat.cast_mul, map_mul, map_mul, z_le]
theorem norm_mem_congruentOne {x : Lˣ} (hx : .ofMul x ∈ congruentOne (primesLyingOver L S) c) :
    .ofMul (Units.map (Algebra.norm K) x) ∈ congruentOne S c := by
  intro v hv
  let Ω := AlgebraicClosure L
  let N := IntermediateField.normalClosure K L Ω
  have : NumberField N := .of_module_finite K N
  obtain ⟨w, rfl⟩ := under_surjective N v
  let u := w.valuation N
  have conjugate (σ : L →ₐ[K] N) : x.map σ ∈ u.higherUnits (u c) := by
    let := σ.toAlgebra
    exact (Valuation.map_mem_higherUnits_iff w.valuation_algebraMap_le_iff).2
      (hx (w.under (𝓞 L)) (by simpa [w.under_under] using hv))
  have norm_eq : (x.map (Algebra.norm K)).map (algebraMap K N) =
      ∏ σ : L →ₐ[K] N, (x.map σ : Nˣ) := by
    ext
    simpa [← (normalClosure.algHomEquiv K L Ω).prod_comp]
      using! Algebra.norm_eq_prod_embeddings K Ω x.1
  refine (Valuation.map_mem_higherUnits_iff w.valuation_algebraMap_le_iff).1 ?_
  simpa [norm_eq] using prod_mem fun σ _ => conjugate σ
end Congruent
abbrev Divisor := HeightOneSpectrum (𝓞 K) →₀ ℤ
namespace Divisor
noncomputable def principal : Additive Kˣ →+ Divisor K where
  toFun x := .ofSupportFinite (fun v => v.ord (x.toMul : K))
    (HeightOneSpectrum.hasFiniteSupport_ord _)
  map_zero' := Finsupp.ext fun _ => Valuation.ord_one _
  map_add' x y := Finsupp.ext fun _ => Valuation.ord_mul _ x.toMul.ne_zero y.toMul.ne_zero
variable {K}
@[simp] theorem principal_apply (x : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    principal K (.ofMul x) v = v.ord (x : K) := rfl
section OfIdeal
open FractionalIdeal
variable {𝔞 𝔟 : FractionalIdeal (𝓞 K)⁰ K} {a : Divisor K}
noncomputable def ofIdeal (𝔟 : FractionalIdeal (𝓞 K)⁰ K) : Divisor K :=
  .ofSupportFinite (𝔟.count K ·) 𝔟.finite_factors
theorem ofIdeal_apply (v : HeightOneSpectrum (𝓞 K)) : ofIdeal 𝔟 v = 𝔟.count K v := rfl
theorem ofIdeal_mul (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) : ofIdeal (𝔞 * 𝔟) = ofIdeal 𝔞 + ofIdeal 𝔟 :=
  Finsupp.ext fun v => count_mul K v h𝔞 h𝔟
theorem ofIdeal_pow (n : ℕ) : ofIdeal (𝔟 ^ n) = n • ofIdeal 𝔟 :=
  Finsupp.ext fun v => count_pow K v n 𝔟
theorem ofIdeal_inv : ofIdeal 𝔟⁻¹ = -ofIdeal 𝔟 := Finsupp.ext fun v => count_inv K v 𝔟
@[simp] theorem ofIdeal_one : ofIdeal (1 : FractionalIdeal (𝓞 K)⁰ K) = 0 :=
  Finsupp.ext (count_one K)
@[simp] theorem ofIdeal_asIdeal (v : HeightOneSpectrum (𝓞 K)) :
    ofIdeal (K := K) v.asIdeal = .single v 1 := by
  classical
  ext w
  rw [ofIdeal_apply, count_maximal, Finsupp.single_apply]
theorem principal_eq_ofIdeal (x : Kˣ) :
    principal K (.ofMul x) = ofIdeal (spanSingleton _ (x : K)) :=
  Finsupp.ext fun v => v.ord_eq_count _
theorem ofIdeal_le_ofIdeal (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) : ofIdeal 𝔞 ≤ ofIdeal 𝔟 ↔ 𝔟 ≤ 𝔞 :=
  (le_iff_forall_count_le h𝔟 h𝔞).symm
theorem ofIdeal_inj (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) : ofIdeal 𝔞 = ofIdeal 𝔟 ↔ 𝔞 = 𝔟 := by
  rw [le_antisymm_iff, ofIdeal_le_ofIdeal h𝔞 h𝔟, ofIdeal_le_ofIdeal h𝔟 h𝔞, ge_antisymm_iff]
theorem principal_eq_zero_iff {x : Kˣ} : principal K (.ofMul x) = 0 ↔
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u = x := by
  have same_ideal :
      principal K (.ofMul x) = 0 ↔ spanSingleton (𝓞 K)⁰ 1 = spanSingleton _ (x : K) := by
    rw [principal_eq_ofIdeal, map_one, ← ofIdeal_inj one_ne_zero (by simp), ofIdeal_one, eq_comm]
  rw [same_ideal, spanSingleton_eq_spanSingleton]
  simp [Units.ext_iff, Units.smul_def, Algebra.smul_def]
noncomputable def sections (a : Divisor K) : FractionalIdeal (𝓞 K)⁰ K := (-a).prod (·.asIdeal ^ ·)
@[simp] theorem sections_ne_zero : sections a ≠ 0 := by
  simp [sections, zpow_ne_zero, HeightOneSpectrum.ne_bot]
@[simp] theorem zero_mem_sections : 0 ∈ sections a := zero_mem _
@[simp] theorem ofIdeal_sections : ofIdeal (sections a) = -a :=
  Finsupp.ext fun v => count_finsuppProd K v _
theorem mem_sections {x : K} :
    x ∈ sections a ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ .exp (a v) := by
  simp [mem_iff_forall_valuation_le, ← ofIdeal_apply]
theorem coe_mem_sections {x : Additive Kˣ} : ↑x.toMul ∈ sections a ↔ 0 ≤ principal K x + a :=
  mem_sections.trans <| forall_congr' fun v => by
    rw [v.valuation_eq_exp_neg_ord x.toMul.ne_zero, WithZero.exp_le_exp]
    exact neg_le_iff_add_nonneg'
theorem bijOn_ofIdeal : Set.BijOn (fun I : Ideal (𝓞 K) => ofIdeal (K := K) I) {⊥}ᶜ (.Ici 0) := by
  refine ⟨fun I _ v => count_coeIdeal_nonneg K v I, fun I hI J hJ eq => ?_, fun a effective => ?_⟩
  · exact coeIdeal_injective ((ofIdeal_inj (coeIdeal_ne_zero.2 hI) (coeIdeal_ne_zero.2 hJ)).1 eq)
  ·
    have integral : sections (-a) ≤ 1 := by simpa [← ofIdeal_le_ofIdeal]
    obtain ⟨I, eq⟩ := le_one_iff_exists_coeIdeal.1 integral
    exact ⟨I, by simp [← coeIdeal_ne_zero (K := K), eq], by simp [eq]⟩
end OfIdeal
instance : Countable (HeightOneSpectrum (𝓞 K)) :=
  have : Countable (Ideal (𝓞 K)) :=
    Set.Countable.of_preimage_singleton fun n =>
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).countable
  HeightOneSpectrum.asIdeal_injective.countable
noncomputable def degree : Divisor K →+ ℝ := Finsupp.weight fun v => v.logNorm
theorem degree_ofIdeal (𝔟 : FractionalIdeal (𝓞 K)⁰ K) :
    degree (ofIdeal 𝔟) = Real.log 𝔟.absNorm := by
  rw [← finsum_count_mul_logNorm, finsum_eq_sum_of_support_subset (s := (ofIdeal 𝔟).support)]
  · simp [degree, Finsupp.weight_apply, Finsupp.sum, ofIdeal_apply]
  · exact Function.support_subset_iff'.2 (by simp +contextual [ofIdeal_apply])
theorem degree_principal (x : Additive Kˣ) :
    degree (principal K x) = Real.log (|Algebra.norm ℚ (x.toMul : K)| : ℚ) := by
  simpa [degree_ofIdeal] using (have eqStep1 := principal_eq_ofIdeal x.toMul; congr(degree ($eqStep1)))
open Classical Finset Real in
theorem card_Icc_le_exp_degree (a : Divisor K) : #(Icc 0 a) ≤ exp (degree a) := by
  have choices (v : HeightOneSpectrum (𝓞 K)) : ∀ k : ℤ, #(Icc 0 k) ≤ exp (k * v.logNorm)
    | (k : ℕ) => by
      have one_lt := HeightOneSpectrum.one_lt_absNorm v
      simpa [HeightOneSpectrum.logNorm, exp_nat_mul, exp_log, one_lt.pos]
        using (Nat.cast_le (α := ℝ)).2 (Nat.lt_pow_self (n := k) one_lt)
    | .negSucc k => by simp [exp_nonneg]
  calc (#(Icc 0 a) : ℝ) = ∏ v ∈ a.support, (#(Icc 0 (a v)) : ℝ) := by simp [Finsupp.card_Icc]
    _ ≤ ∏ v ∈ a.support, exp (a v * v.logNorm) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun v _ => choices v (a v)
    _ = exp (degree a) := by simp [degree, Finsupp.weight_apply, Finsupp.sum, exp_sum]
section Support
variable {T : Set (HeightOneSpectrum (𝓞 K))} {a : Divisor K} {v : HeightOneSpectrum (𝓞 K)}
omit [NumberField K]
noncomputable def supportedOn (T : Set (HeightOneSpectrum (𝓞 K))) : AddSubgroup (Divisor K) :=
  (Finsupp.supported ℤ ℤ T).toAddSubgroup
theorem mem_supportedOn : a ∈ supportedOn T ↔ ∀ v ∉ T, a v = 0 := Finsupp.mem_supported' ℤ a
theorem single_mem_supportedOn (hv : v ∈ T) (k : ℤ) : Finsupp.single v k ∈ supportedOn T :=
  Finsupp.single_mem_supported ℤ k hv
theorem supportedOn_le_iff {H : AddSubgroup (Divisor K)} :
    supportedOn T ≤ H ↔ ∀ v ∈ T, Finsupp.single v 1 ∈ H := by
  simp [supportedOn, Finsupp.supported_eq_span_single, Submodule.span_int_eq_addSubgroupClosure,
    Set.subset_def]
theorem isCompl_supportedOn : IsCompl (supportedOn T) (supportedOn Tᶜ) :=
  AddSubgroup.toIntSubmodule.symm.isCompl
    ⟨Finsupp.disjoint_supported_supported disjoint_compl_right,
      Finsupp.codisjoint_supported_supported isCompl_compl.codisjoint⟩
end Support
variable {S : Set (HeightOneSpectrum (𝓞 K))} {c m : ℕ}
theorem comap_principal_supportedOn :
    (supportedOn S).comap (principal K) = (S.unit K).toAddSubgroup :=
  AddSubgroup.ext fun x => mem_supportedOn.trans
    (forall₂_congr fun v _ => v.ord_eq_zero_iff x.toMul.ne_zero)
theorem congruentOne_le_unit : congruentOne S c ≤ (Sᶜ.unit K).toAddSubgroup :=
  fun _ hx v mem => (hx v (not_not.1 mem)).1
theorem congruentOne_one : congruentOne S 1 = (Sᶜ.unit K).toAddSubgroup :=
  congruentOne_le_unit.antisymm fun x hx v hv => by
    simpa [Valuation.mem_higherUnits_one] using hx v (not_not.2 hv)
theorem relIndex_congruentOne_unit_mem_Icc (hc : c ≠ 0) :
    (congruentOne S c).relIndex (Sᶜ.unit K).toAddSubgroup ∈ Set.Icc 1 (c ^ finrank ℚ K) := by
  simpa [congruentOne_one] using relIndex_congruentOne_mul_mem_Icc_pow_finrank S 1 hc
variable (S c) in
noncomputable def ray : AddSubgroup (Divisor K) := (congruentOne S c).map (principal K)
theorem ray_mono (dvd : c ∣ m) : ray S m ≤ ray S c :=
  AddSubgroup.map_mono (congruentOne_mono subset_rfl dvd)
theorem ray_le_supportedOn : ray S c ≤ supportedOn Sᶜ :=
  AddSubgroup.map_le_iff_le_comap.2 (congruentOne_le_unit.trans comap_principal_supportedOn.ge)
theorem mem_ray_of_mem_sup {a : Divisor K} (mem : a ∈ supportedOn S ⊔ ray S c)
    (prime_to : a ∈ supportedOn Sᶜ) : a ∈ ray S c := by
  have modular : (supportedOn S ⊔ ray S c) ⊓ supportedOn Sᶜ = ray S c := by
    rw [sup_comm, sup_inf_assoc_of_le _ ray_le_supportedOn, isCompl_supportedOn.inf_eq_bot,
      sup_bot_eq]
  exact modular.le ⟨mem, prime_to⟩
theorem exists_principal_add_nonneg (a : Divisor K) : ∃ x, 0 ≤ principal K x + a ∧
    ∀ v, (principal K x + a) v ≤ v.ord ((discr K).natAbs.factorial : K) := by
  obtain ⟨m, ⟨pos, le⟩, x, ne, order⟩ := exists_ord_sub_mem_Icc (-a).hasFiniteSupport
  refine ⟨.ofMul (.mk0 x ne), fun v => by simpa using (order v).1, fun v => ?_⟩
  grw [← v.ord_natCast_le_of_dvd (by positivity) (Nat.dvd_factorial pos le)]
  simpa using (order v).2
theorem supportedOn_sup_range_principal (large : (discr K).natAbs.factorial ∣ m) :
    supportedOn (primesDividing K m) ⊔ (principal K).range = ⊤ := by
  refine top_unique fun a _ => ?_
  obtain ⟨x, effective, le⟩ := exists_principal_add_nonneg a
  have small : principal K x + a ∈ supportedOn (primesDividing K m) :=
    mem_supportedOn.2 fun v off =>
      ((le v).trans_eq (v.ord_natCast_of_not_dvd (mt (·.trans large) off))).antisymm (effective v)
  exact AddSubgroup.mem_sup.2 ⟨_, small, _, ⟨-x, rfl⟩, by simp⟩
theorem index_range_principal_mem_Icc :
    (principal K).range.index ∈ Set.Icc 1 ((discr K).natAbs.factorial ^ finrank ℚ K) := by
  classical
  set N := (discr K).natAbs.factorial
  have pos : 0 < N := Nat.factorial_pos _
  let d := principal K (.ofMul (.mk0 N (mod_cast pos.ne')))
  have onto : Function.Surjective fun b : Finset.Icc 0 d => (b : Divisor K ⧸ (principal K).range) :=
    QuotientAddGroup.mk_surjective.forall.2 fun a =>
      have ⟨x, small⟩ := exists_principal_add_nonneg a
      ⟨⟨principal K x + a, Finset.mem_Icc.2 small⟩, by simp⟩
  have norm_eq : Real.exp (degree d) = N ^ finrank ℚ K := by
    simp [d, degree_principal, Algebra.norm_natCast, Real.exp_nat_mul, Real.exp_log, pos]
  have count : Nat.card (Finset.Icc 0 d) ≤ N ^ finrank ℚ K := by
    rw [Nat.card_eq_finsetCard]
    exact mod_cast (card_Icc_le_exp_degree d).trans_eq norm_eq
  have := Finite.of_surjective _ onto
  exact ⟨Nat.card_pos, (Nat.card_le_card_of_surjective _ onto).trans count⟩
instance finiteIndex_range_principal : (principal K).range.FiniteIndex :=
  ⟨Nat.one_le_iff_ne_zero.1 index_range_principal_mem_Icc.1⟩
theorem exists_nsmul_mem_sup_ray (hc : c ≠ 0) :
    ∃ e ∈ Set.Icc 1 ((c * (discr K).natAbs.factorial) ^ finrank ℚ K),
      ∀ a, e • a ∈ supportedOn S ⊔ ray S c := by
  let r := (congruentOne S c).relIndex (Sᶜ.unit K).toAddSubgroup
  let h := (principal K).range.index
  obtain ⟨r_pos, r_le⟩ := relIndex_congruentOne_unit_mem_Icc (S := S) hc
  obtain ⟨h_pos, h_le⟩ := index_range_principal_mem_Icc (K := K)
  refine ⟨r * h, ⟨one_le_mul r_pos h_pos, by grw [mul_pow, ← r_le, ← h_le]⟩, fun a => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    AddSubgroup.mem_sup.1 ((isCompl_supportedOn (T := S)).sup_eq_top.ge (AddSubgroup.mem_top a))
  obtain ⟨x, eq⟩ : h • b ∈ (principal K).range := AddSubgroup.nsmul_index_mem _ b
  have unit : x ∈ (Sᶜ.unit K).toAddSubgroup :=
    comap_principal_supportedOn.le (by simpa [eq] using nsmul_mem hb h)
  have mem : (r * h) • b ∈ ray S c :=
    ⟨r • x, AddSubgroup.nsmul_relIndex_mem _ unit, by rw [map_nsmul, eq, mul_smul]⟩
  rw [smul_add]
  exact AddSubgroup.add_mem_sup (nsmul_mem ha _) mem
variable (K) {L} in
noncomputable def norm : Divisor L →+ Divisor K :=
  Finsupp.weight fun w => .single (w.under (𝓞 K)) (w.asIdeal.inertiaDeg (𝓞 K))
omit [NumberField K] [NumberField L] in
@[simp] theorem norm_single (w : HeightOneSpectrum (𝓞 L)) (k : ℤ) :
    norm K (.single w k) = .single (w.under (𝓞 K)) (k * w.asIdeal.inertiaDeg (𝓞 K)) := by
  simp [norm, Finsupp.weight_single]
set_option maxHeartbeats 640000 in
theorem norm_ofIdeal {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) :
    norm K (ofIdeal (K := L) I) = ofIdeal (relNorm (𝓞 K) I) := by
  refine Ideal.induction_on_heightOneSpectrum (R := 𝓞 L) (I := I) (P := fun A : Ideal (𝓞 L) => norm K (ofIdeal (K := L) A) = ofIdeal (relNorm (𝓞 K) A)) hI (by simp) fun w I ne ih => ?_
  rw [map_mul, relNorm_eq_pow_of_isMaximal w.asIdeal (w.under (𝓞 K)).asIdeal]
  simp [ofIdeal_mul, ofIdeal_pow, FractionalIdeal.coeIdeal_pow, HeightOneSpectrum.ne_bot, ne, ih,
    -HeightOneSpectrum.under_asIdeal]
theorem norm_principal (x : Lˣ) :
    norm K (principal L (.ofMul x)) = principal K (.ofMul (Units.map (Algebra.norm K) x)) := by
  have integral {a : 𝓞 L} (ha : (a : L) ≠ 0) : norm K (principal L (.ofMul (.mk0 _ ha))) =
      principal K (.ofMul (Units.map (Algebra.norm K) (.mk0 _ ha))) := by
    have ne_bot : span {a} ≠ ⊥ := by simpa using ha
    simpa [principal_eq_ofIdeal, relNorm_singleton, FractionalIdeal.coeIdeal_span_singleton,
      Algebra.algebraMap_intNorm (L := L)] using norm_ofIdeal (K := K) L ne_bot
  obtain ⟨a, b, -, eq⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (x : L)
  obtain ⟨ha, hb⟩ := div_ne_zero_iff.1 (eq.trans_ne x.ne_zero)
  obtain rfl : .mk0 _ ha / .mk0 _ hb = x := Units.ext (by simpa using eq)
  simp only [map_div, ofMul_div, map_sub, integral]
theorem ray_le_comap_norm : ray (primesLyingOver L S) m ≤ (ray S m).comap (norm K) :=
  AddSubgroup.map_le_iff_le_comap.2 fun x hx =>
    ⟨_, norm_mem_congruentOne L S hx, (norm_principal L x.toMul).symm⟩
omit [NumberField K] [NumberField L] in
theorem supportedOn_le_comap_norm :
    supportedOn (primesLyingOver L S) ≤ (supportedOn S).comap (norm K) :=
  supportedOn_le_iff.2 fun w mem => by simpa using single_mem_supportedOn (T := S) mem _
end Divisor
open Divisor AddSubgroup
variable {K} (S : Set (HeightOneSpectrum (𝓞 K)))
theorem finite_and_finrank_unit [Fintype S] : Module.Finite ℤ (S.unit K).toAddSubgroup ∧
    finrank ℤ (S.unit K).toAddSubgroup + 1 = Fintype.card S + Fintype.card (InfinitePlace K) := by
  rw [← comap_principal_supportedOn]
  let U := (supportedOn S).comap (principal K)
  let e := Finsupp.supportedEquivFinsupp (R := ℤ) (M := ℤ) S
  have : Module.Finite ℤ (supportedOn S) := .equiv e.symm
  let f := ((principal K).addSubgroupComap (supportedOn S)).toIntLinearMap
  have principal_le : (principal K).range.addSubgroupOf _ ≤ f.range.toAddSubgroup := by
    rintro ⟨_, mem⟩ ⟨x, rfl⟩
    exact ⟨⟨x, mem⟩, rfl⟩
  have := finiteIndex_of_le principal_le
  have divisors : finrank ℤ f.range = Fintype.card S :=
    (finrank_eq_of_finiteIndex f.range.toAddSubgroup).trans (e.finrank_eq.trans (by simp))
  let ι : Additive (𝓞 K)ˣ →ₗ[ℤ] U :=
    ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).toAdditive.codRestrict _ fun x =>
      ker_le_comap _ _ (principal_eq_zero_iff.2 ⟨x, rfl⟩)).toIntLinearMap
  have injective : Function.Injective ι := fun _ _ eq =>
    Units.map_injective RingOfIntegers.coe_injective congr($eq.1)
  have units : f.ker = ι.range := Submodule.ext fun x => by
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff]
    exact principal_eq_zero_iff
  have : Module.Finite ℤ U :=
    .of_exact (f := ι) (by simp [LinearMap.exact_iff, units]) f.surjective_rangeRestrict
  refine ⟨this, ?_⟩
  rw [← f.finrank_range_add_finrank_ker, divisors, units, ι.finrank_range_of_inj injective,
    Units.finrank_eq, add_assoc, Units.rank, Nat.sub_add_cancel Fintype.card_pos]
theorem comap_nsmul_unit (n : ℕ) [NeZero n] :
    (S.unit K).toAddSubgroup.comap (nsmulAddMonoidHom n) = (S.unit K).toAddSubgroup :=
  AddSubgroup.ext fun _ => forall₂_congr fun _ _ => by simp [NeZero.ne n]
end NumberField
end

-- Lib.Height.Canonical
section
open Filter Topology
variable {G : Type*} [AddCommGroup G]
namespace QuadraticMap
theorem map_zsmul_eq (Q : QuadraticMap ℤ G ℝ) (n : ℤ) (x : G) : Q (n • x) = n ^ 2 * Q x := by
  simpa [pow_two] using Q.map_smul n x
theorem map_nsmul_eq (Q : QuadraticMap ℤ G ℝ) (n : ℕ) (x : G) : Q (n • x) = n ^ 2 * Q x :=
  mod_cast Q.map_zsmul_eq n x
theorem map_add_add_map_sub (Q : QuadraticMap ℤ G ℝ) (a b : G) :
    Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b := by
  simp [sub_eq_add_neg, QuadraticMap.map_add Q]
  ring
theorem sum_sum_polarBilin (Q : QuadraticMap ℤ G ℝ) {κ : Type*} [Fintype κ] (z : κ → G) :
    ∑ a, ∑ b, Q.polarBilin (z a) (z b) = 2 * Q (∑ a, z a) := by
  simp only [← map_sum, ← LinearMap.sum_apply]
  simp [-map_sum]
def ofParallelogram (q : G → ℝ) (law : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) :
    QuadraticMap ℤ G ℝ :=
  have add (a b c : G) : polar q (a + b) c = polar q a c + polar q b c := by
    grind [polar, law (a + b) c, law b c, law a (b - c), law (a + c) b, add_sub_assoc a b c,
      sub_sub_eq_add_sub a b c, add_right_comm a b c]
  have smul (r : ℤ) (a b : G) : polar q (r • a) b = r • polar q a b :=
    map_zsmul (AddMonoidHom.mk' (polar q · b) (add · · b)) r a
  have diagonal (a : G) : q a = polar q a a / 2 := by
    have zero : q 0 = 0 := by grind [law 0 0, sub_self, add_zero]
    grind [polar, law a a, sub_self]
  have square (r : ℤ) (a : G) : q (r • a) = (r * r) • q a := by
    rw [diagonal, smul, polar_comm, smul, diagonal a, smul_smul, smul_div_assoc]
  .ofPolar q square add smul
end QuadraticMap
namespace Height
theorem exists_quadraticMap_mem_Icc {h : G → ℝ} {C : ℝ}
    (lower : ∀ a b, 2 * h a + 2 * h b ≤ h (a + b) + h (a - b))
    (upper : ∀ a, h (a + a) ≤ 4 * h a + 3 * C) :
    ∃ q : QuadraticMap ℤ G ℝ, ⇑q ∈ Set.Icc h (h · + C) := by
  let S := {g ∈ Set.Icc h (h · + C) | ∀ a b, 2 * g a + 2 * g b ≤ g (a + b) + g (a - b)}
  have closed : IsClosed S := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    exact isClosed_Icc.inter <|
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)
  let Φ (g : G → ℝ) (a) := g (a + a) / 4
  have mono : Monotone Φ := fun _ _ le a ↦ by grind [le (a + a)]
  have grows : h ≤ Φ h := fun a ↦ by grind [lower a a, lower 0 0, sub_self, add_zero]
  have keeps : S.MapsTo Φ S := fun g ⟨⟨ge, le⟩, law⟩ ↦ by
    refine ⟨⟨grows.trans (mono ge), fun a ↦ by grind [le (a + a), upper a]⟩, fun a b ↦ ?_⟩
    simp only [Φ, add_add_add_comm a b, sub_add_sub_comm]
    linarith [law (a + a) (b + b)]
  have le_add : h ≤ (h · + C) := fun a ↦ by grind [grows a, upper a]
  have mem (n) : Φ^[n] h ∈ S := keeps.iterate n ⟨⟨le_rfl, le_add⟩, lower⟩
  obtain ⟨q, limit⟩ : ∃ q, Tendsto (Φ^[·] h) atTop (𝓝 q) :=
    ⟨_, tendsto_atTop_ciSup (mono.monotone_iterate_of_le_map grows)
      (bddAbove_Icc.mono (Set.range_subset_iff.2 (mem · |>.1)))⟩
  have double : ∀ a, q (a + a) / 4 = q a :=
    congrFun (isFixedPt_of_tendsto_iterate limit (by fun_prop))
  obtain ⟨between, half⟩ : q ∈ S := closed.mem_of_tendsto limit (.of_forall mem)
  refine ⟨.ofParallelogram q fun a b ↦ ?_, between⟩
  have reverse : 2 * q (a + b) + 2 * q (a - b) ≤ q (a + a) + q (b + b) := by
    simpa using half (a + b) (a - b)
  linarith [half a b, double a, double b]
theorem tendsto_sq_mul_add_div_sq (a C : ℝ) :
    Tendsto (fun n : ℕ ↦ (n ^ 2 * a + C) / n ^ 2) atTop (𝓝 a) :=
  .congr' ((eventually_ne_atTop 0).mono fun n ne ↦ by simp [field]) <| add_zero a ▸ (tendsto_const_div_pow C 2 two_ne_zero).const_add a
theorem tendsto_div_sq {q : QuadraticMap ℤ G ℝ} {h : G → ℝ} {B E : ℝ}
    (mem : ∀ y, B + q y - h y ∈ Set.Icc 0 E) (x : G) :
    Tendsto (fun n : ℕ ↦ h (n • x) / n ^ 2) atTop (𝓝 (q x)) := by
  refine (tendsto_sq_mul_add_div_sq _ (B - E)).squeeze (tendsto_sq_mul_add_div_sq _ B) ?_ ?_ <;>
    exact fun n ↦ div_le_div_of_nonneg_right (by grind [mem (n • x), q.map_nsmul_eq n x])
      (sq_nonneg _)
end Height
theorem PlaceSystem.exists_hasDegree_tendsto_div_sq {Ω P : Type} [Field Ω] [IsAlgClosed Ω]
    {𝒱 : PlaceSystem Ω P} [𝒱.HasProductFormula] {F : P → ℝ} {h C : ℤ → ℝ}
    (square : ∀ r k : ℤ, 𝒱.DegreeGE (2 * k ^ 2 * F ·) (h (r + k) + h (r - k) - C r) ∧
      𝒱.DegreeLE (2 * k ^ 2 * F ·) (h (r + k) + h (r - k) + C r)) :
    ∃ a, 𝒱.HasDegree F a ∧ Tendsto (fun n : ℕ ↦ h n / n ^ 2) atTop (𝓝 a) := by
  let a := 𝒱.degree F
  have degree : 𝒱.HasDegree F a := hasDegree_degree fun ε pos ↦ by
    obtain ⟨k, ne, small⟩ : ∃ k ≠ (0 : ℕ), C 0 / k ^ 2 ≤ ε := ((eventually_ne_atTop 0).and
      ((tendsto_const_div_pow _ 2 two_ne_zero).eventually_le_const pos)).exists
    obtain ⟨lower, upper⟩ := square 0 k
    exact ⟨_, (lower.div_const (2 * k ^ 2)).mono (by simp [neg_div, ne]) (neg_div ..).le,
      (upper.div_const (2 * k ^ 2)).mono (by simp [ne]) (by linear_combination small)⟩
  have close (r k : ℤ) : |h (r + k) + h (r - k) - 2 * k ^ 2 * a| ≤ C r := by
    obtain ⟨upper, lower⟩ := degree.const_mul (2 * k ^ 2)
    exact abs_le.2 ⟨by linarith [lower.le (square r k).2], by linarith [(square r k).1.le upper]⟩
  let D := |h 1| + |a| + |C 0| + |C 1|
  have step (n : ℤ) : |h (n + 2) - h n - (4 * n + 4) * a| ≤ 2 * D := by
    have one : |h (n + 2) + h (-n) - 2 * (n + 1) ^ 2 * a| ≤ C 1 := by
      simpa [add_assoc, add_left_comm] using close 1 (n + 1)
    grind [close 0 n]
  have linear (n : ℕ) : |h n - n ^ 2 * a| ≤ D * (n + 1) := by
    induction n using Nat.twoStepInduction with
    | zero => grind [close 0 0]
    | one => grind
    | more n ih _ =>
      convert (abs_add_le ..).trans (add_le_add ih (step n)) using 2 <;> push_cast <;> ring
  have near (n : ℕ) (ne : n ≠ 0) : |h n / n ^ 2 - a| ≤ D / n ^ 1 + D / n ^ 2 := by
    simpa [div_sub', abs_div, ne, field] using linear n
  have limit : Tendsto (fun n : ℕ ↦ h n / n ^ 2) atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (by simp) ((eventually_ne_atTop 0).mono near) <| add_zero (0 : ℝ) ▸
      (tendsto_const_div_pow D 1 one_ne_zero).add (tendsto_const_div_pow D 2 two_ne_zero)
  exact ⟨a, degree, limit⟩
end

-- Lib.Height.Ratio
section
open NumberField Real AbsoluteValue Height
variable {κ κ' F : Type} [Field F] [Algebra F ℂ] {k : IntermediateField F ℂ} {v : κ → ℂ}
instance Complex.isAlgebraic_algebraicClosure : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) :=
  algebraicClosure.isAlgebraic ℚ ℂ
def HasRatiosIn {κ : Type} (S : Set ℂ) (v : κ → ℂ) : Prop := ∀ i j, v i / v j ∈ S
theorem HasRatiosIn.mono {S T : Set ℂ} (h : HasRatiosIn S v) (subset : S ⊆ T) : HasRatiosIn T v :=
  fun i j => subset (h i j)
theorem HasRatiosIn.proportional_comp {S : Set ℂ} {σ : ℂ ≃+* ℂ} (h : HasRatiosIn S v)
    (fixes : σ ∈ fixingSubgroup (ℂ ≃+* ℂ) S) : Proportional v (σ ∘ v) := by
  obtain rfl | v_ne := eq_or_ne v 0
  · exact ⟨1, one_ne_zero, by simp⟩
  obtain ⟨c₀, ne_zero⟩ : ∃ c₀, v c₀ ≠ 0 := Function.ne_iff.1 v_ne
  exact .of_div_eq ((map_ne_zero σ).2 ne_zero) fun c ↦ by simpa using fixes ⟨_, h c c₀⟩
theorem Proportional.map_div_eq {σ : ℂ ≃+* ℂ} (h : Proportional v (σ ∘ v)) (c c' : κ) :
    σ (v c / v c') = v c / v c' :=
  (map_div₀ σ ..).trans (h.div_eq c c')
theorem HasRatiosIn.of_forall_ringEquiv
    (fixed : ∀ σ ∈ fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ), Proportional v (σ ∘ v)) :
    HasRatiosIn k v :=
  fun c c' ↦ k.mem_of_forall_ringEquiv_eq fun σ fixes ↦
    (fixed σ ((mem_fixingSubgroup_iff _).2 fixes)).map_div_eq c c'
theorem HasRatiosIn.of_proportional {S : Set ℂ} {w : κ' → ℂ} {f : κ' → κ} (h : HasRatiosIn S v)
    (same : Proportional w (v ∘ f)) : HasRatiosIn S w := fun i j => by
  simpa only [← same.div_eq i j] using! h (f i) (f j)
theorem Proportional.hasRatiosIn_adjoin {x : κ → ℂ} (h : Proportional v x) :
    HasRatiosIn (IntermediateField.adjoin F (Set.range x)) v := fun i j => by
  simp [← h.div_eq, div_mem, IntermediateField.mem_adjoin_of_mem]
open IntermediateField in
theorem exists_hasRatiosIn_of_encard_le {C : Set (Submodule ℂ (κ → ℂ))} {d : ℕ}
    (few : C.encard ≤ d) (conjugates : ∀ τ : Gal(ℂ/F), ℂ ∙ (τ ∘ v) ∈ C) :
    ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧ Module.finrank F L ≤ d ∧
      HasRatiosIn L v := by
  let H := MulAction.stabilizer Gal(ℂ/F) fun p : κ × κ ↦ v p.1 / v p.2
  obtain ⟨finite : Finite C, card_le : Nat.card C ≤ d⟩ :=
    Set.encard_le_coe_iff_finite_ncard_le.1 few
  have coset (a b : Gal(ℂ/F)) (same : ℂ ∙ (a ∘ v) = ℂ ∙ (b ∘ v)) : b⁻¹ * a ∈ H :=
    funext fun p ↦ b.injective (by simpa using (proportional_iff_span_eq.2 same).symm.div_eq ..)
  obtain ⟨pos, le⟩ := H.index_mem_Icc_of_fibers (fun τ ↦ (⟨_, conjugates τ⟩ : C))
    fun a b same ↦ coset a b congr($same.1)
  have : H.FiniteIndex := ⟨Nat.ne_zero_of_lt pos⟩
  exact ⟨FixedPoints.intermediateField H, inferInstance,
    (finrank_fixedPoints_le_index H).trans (le.trans card_le), fun i j τ ↦ congrFun τ.2 (i, j)⟩
theorem HasRatiosIn.isOffZeroLocus {S 𝓑} (h : HasRatiosIn S v) (off : IsOffZeroLocus 𝓑 v) :
    IsOffZeroLocus 𝓑 v S :=
  off.imp fun _ => .imp_right fun charts j hj => ⟨(charts j hj).1, (h · j)⟩
theorem HasRatiosIn.isIntegral [Algebra.IsAlgebraic ℚ k] (h : HasRatiosIn k v) (i j : κ) :
    IsIntegral ℚ (v i / v j) :=
  (Algebra.IsIntegral.isIntegral (⟨_, h i j⟩ : k)).algebraMap
theorem HasRatiosIn.segreProduct {w : κ' → ℂ} (hv : HasRatiosIn k v) (hw : HasRatiosIn k w) :
    HasRatiosIn k (segreProduct v w) := fun i j => by
  simpa only [div_mul_div_comm] using! mul_mem (hv i.1 j.1) (hw i.2 j.2)
theorem HasRatiosIn.of_segreProduct {S : Set ℂ} {w : κ' → ℂ}
    (h : HasRatiosIn S (portSegre v w)) (ne : portSegre v w ≠ 0) :
    HasRatiosIn S v ∧ HasRatiosIn S w :=
  have ⟨_, entry⟩ := Function.ne_iff.1 ne
  (Proportional.rfl.column_and_row_of_segreProduct entry).imp h.of_proportional h.of_proportional
theorem HasRatiosIn.pow (h : HasRatiosIn k v) (n : ℕ) : HasRatiosIn k (v · ^ n) := fun i j => by
  simpa only [div_pow] using! pow_mem (h i j) n
theorem HasRatiosIn.exists_proportional (h : HasRatiosIn k v) (ne : v ≠ 0) :
    ∃ (x : κ → k) (i : κ), x i = 1 ∧ Proportional v (algebraMap k ℂ ∘ x) :=
  have ⟨i, (chart : v i ≠ 0)⟩ := Function.ne_iff.1 ne
  ⟨fun j ↦ ⟨v j / v i, h j i⟩, i, Subtype.ext (div_self chart), .div chart⟩
variable [Fintype κ] [Fintype κ']
theorem Proportional.absLogHeight_eq {w : κ → ℂ} (h : Proportional v w) :
    absLogHeight w = absLogHeight v :=
  have ⟨_, ne, eq⟩ := h
  eq ▸ absLogHeight_const_mul v ne
theorem Proportional.absLogHeight_eq_of_comp {L Φ : Type*} [Field L] [CharZero L] [FunLike Φ L ℂ]
    [RingHomClass Φ L ℂ] {φ : Φ} {x : κ → L} (h : Proportional v (φ ∘ x)) :
    absLogHeight v = absLogHeight x :=
  h.absLogHeight_eq.symm.trans (absLogHeight_map φ x)
theorem absLogHeight_segreProduct [Algebra.IsAlgebraic ℚ k] {w : κ' → ℂ} (hv : HasRatiosIn k v)
    (hw : HasRatiosIn k w) (v_ne : v ≠ 0) (w_ne : w ≠ 0) :
    absLogHeight (segreProduct v w) = absLogHeight v + absLogHeight w := by
  have largest (u : AbsoluteValue ℂ ℝ) :
      log (⨆ c, u (segreProduct v w c)) = log (⨆ i, u (v i)) + log (⨆ j, u (w j)) := by
    rw [← log_mul (u.iSup_apply_pos v_ne).ne' (u.iSup_apply_pos w_ne).ne']
    exact congrArg log (iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg ..)
  have sum := (hasDegree_log_iSup hv.isIntegral).add (hasDegree_log_iSup hw.isIntegral)
  exact (hasDegree_log_iSup (hv.segreProduct hw).isIntegral).degree_eq.symm.trans
    (sum.congr largest rfl).degree_eq
theorem absLogHeight_prod_le [Algebra.IsAlgebraic ℚ k] {α : Type} [Fintype α] (h : HasRatiosIn k v)
    (f : α → κ' → κ) : absLogHeight (fun j => ∏ l, v (f l j)) ≤
      Fintype.card α * absLogHeight v := by
  obtain ⟨a, ha, x, rfl⟩ := k.exists_eq_mul_coe_of_div_mem h
  grw [absLogHeight_const_mul _ ha, absLogHeight_coe, ← absLogHeight_prod_comp_le x f]
  simp [← absLogHeight_coe k, Finset.prod_mul_distrib, absLogHeight_const_mul, ha]
theorem HasRatiosIn.absLogHeight_le_of_proportional [Algebra.IsAlgebraic ℚ k] {w : κ' → ℂ}
    {f : κ' → κ} (h : HasRatiosIn k v) (same : Proportional w (v ∘ f)) :
    absLogHeight w ≤ absLogHeight v := by
  rw [← same.absLogHeight_eq]
  simpa using! absLogHeight_prod_le h fun _ : Unit => f
theorem HasRatiosIn.absLogHeight₁_div_le [Algebra.IsAlgebraic ℚ k] (h : HasRatiosIn k v) (i j : κ) :
    absLogHeight₁ (v i / v j) ≤ absLogHeight v := by
  obtain ⟨a, ha, x, rfl⟩ := k.exists_eq_mul_coe_of_div_mem h
  rw [absLogHeight_const_mul _ ha, absLogHeight_coe, mul_div_mul_left _ _ ha]
  exact (absLogHeight₁_coe k (x i / x j)).trans_le (absLogHeight₁_div_le_absLogHeight x i j)
theorem HasRatiosIn.closedBall_of_finrank_mul_absLogHeight_le [NumberField k] (h : HasRatiosIn k v)
    {R : ℝ}
    (le : Module.finrank ℚ k * absLogHeight v ≤ R) :
      HasRatiosIn (Metric.closedBall 0 (exp R)) v := by
  intro i j
  let x : k := ⟨v i / v j, h i j⟩
  grw [mem_closedBall_zero_iff, ← le, ← h.absLogHeight₁_div_le i j, absLogHeight₁_coe k x,
    ← abs_log_norm_le_finrank_mul_absLogHeight₁ x (algebraMap k ℂ), ← le_abs_self]
  exact le_exp_log _
end

-- Lib.Height.Growth
section
open Real AbsoluteValue Set
theorem NumberField.isAlgebraic_and_absLogHeight₁_le {κ : Type} [Finite κ] {z : ℂ} {y : κ → ℂ}
    (hy : ∀ j, IsAlgebraic ℚ (y j)) {D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (finite : ∀ (O : ValuationSubring ℂ), ∀ s ∈ O, (∀ j, s * y j ∈ O) → s ^ D * z ∈ O)
    (infinite : ∀ σ : ℂ ≃+* ℂ, ∀ l ≥ 0, (∀ j, log⁺ ‖σ (y j)‖ ≤ l) →
      ‖σ z‖ ≤ exp (D * l + B)) :
    IsAlgebraic ℚ z ∧ absLogHeight₁ z ≤ D * affineAbsLogHeight y + B := by
  let x (o : Option κ) := o.elim 1 y
  have hx : ∀ o, IsAlgebraic ℚ (x o) := Option.forall.2 ⟨isAlgebraic_one, hy⟩
  let F (w : AbsoluteValue ℂ ℝ) := D * log (⨆ o, w (x o)) + B * w.arch
  have degree : arithmeticPlaces.DegreeLE F (D * affineAbsLogHeight y + B) := by
    have height := hasDegree_log_iSup fun j k ↦ ((hx j).mul (hx k).inv).isIntegral
    exact (height.upper.const_mul D).add (degreeLE_mul_arch B)
  suffices le : ∀ w, w.IsPlace → ∀ k, w (![z, 1] k) ≤ exp (F w) by
    rw [absLogHeight₁_eq_absLogHeight]
    exact ⟨by simpa using degree.isAlgebraic_div le 0 1, degree.absLogHeight_le le (by simp)⟩
  intro w hw
  obtain ⟨o, sup_eq⟩ : ∃ o, w (x o) = ⨆ k, w (x k) := exists_eq_ciSup_of_finite
  obtain ⟨one_le, largest⟩ : 1 ≤ w (x o) ∧ ∀ k, w (y k) ≤ w (x o) := by
    simpa [Option.forall, x] using fun k ↦ (Finite.le_ciSup _ k).trans sup_eq.ge
  suffices w z ≤ exp (D * log (w (x o)) + B * w.arch) by
    simpa [Fin.forall_fin_two, F, ← sup_eq, this] using by positivity [log_nonneg one_le]
  obtain σ | padic := hw
  ·
    let K := Subfield.closure (insert z (range y))
    have : Countable K := Subfield.countable_closure ((countable_range y).insert z)
    obtain ⟨τ, agrees⟩ : ∃ τ : ℂ ≃+* ℂ, ∀ a : K, τ a = σ a :=
      Complex.exists_ringEquiv_apply_eq K.subtype (σ.comp K.subtype)
    have at_z : τ z = σ z := agrees ⟨z, Subfield.subset_closure (by simp)⟩
    have at_y (k) : τ (y k) = σ (y k) := agrees ⟨y k, Subfield.subset_closure (by simp)⟩
    have y_le (k) : log⁺ ‖τ (y k)‖ ≤ log (place σ (x o)) := by
      grw [at_y, posLog_eq_log_max_one (norm_nonneg _), ← max_le one_le (largest k)]
      rfl
    simpa [at_z] using infinite τ _ (log_nonneg one_le) y_le
  ·
    have pos : 0 < w (x o) := one_pos.trans_le one_le
    have quotient : w ((x o)⁻¹ ^ D * z) ≤ 1 :=
      finite (w.valuationSubring padic.isNonarchimedean) _ (by simp [inv_le_one₀, pos, one_le])
        (by simp [inv_mul_le_one₀, pos, largest])
    simpa [arch, padic.isNonarchimedean, exp_nat_mul, exp_log, inv_mul_le_one₀, pos] using quotient
end
