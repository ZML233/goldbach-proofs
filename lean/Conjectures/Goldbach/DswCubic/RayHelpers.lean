import Conjectures.Goldbach.DswCubic.Basic
import Conjectures.Goldbach.DswCubic.AsymmetricRough
import Conjectures.Goldbach.DswCubic.ConditionalSmoothingBox
import Conjectures.Goldbach.DswCubic.PrimeJetRayLabels
import Conjectures.Goldbach.DswCubic.DyadicSieve
import Conjectures.Goldbach.FfsumOdd.RoughTools
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic

open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.ConditionalSmoothingBox DswCubicOT.PrimeJetRayLabels

namespace DswCubicOT.DiagonalPrimeSieveMass
noncomputable section

abbrev MonicPrime (F : Type*) [Field F] := {P : F[X] // P.Monic ∧ Irreducible P}

def productLabel {F : Type*} [Field F] (R : Finset (MonicPrime F)) : F[X] :=
  ∏ P ∈ R, P.1

theorem productLabel_monic {F : Type*} [Field F] (R : Finset (MonicPrime F)) :
    (productLabel R).Monic :=
  Polynomial.monic_prod_of_monic R (fun P => P.1) (fun P _ => P.2.1)

theorem productLabel_natDegree {F : Type*} [Field F] (R : Finset (MonicPrime F)) :
    (productLabel R).natDegree = ∑ P ∈ R, P.1.natDegree :=
  Polynomial.natDegree_prod_of_monic R (fun P => P.1) (fun P _ => P.2.1)

theorem primeSubset_prod_dvd_iff {F : Type*} [Field F] (R : Finset (MonicPrime F)) (A : F[X]) :
    productLabel R ∣ A ↔ ∀ P ∈ R, P.1 ∣ A := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [productLabel]
  | @insert P S hPS ih =>
    rw [productLabel, Finset.prod_insert hPS]
    have hcop : IsCoprime P.1 (productLabel S) := by
      refine IsCoprime.prod_right fun Q hQ => ?_
      have hne : P.1 ≠ Q.1 := fun h => hPS (Subtype.ext h ▸ hQ)
      exact (P.2.2.prime.coprime_iff_not_dvd).mpr fun hd =>
        hne (Polynomial.eq_of_monic_of_associated P.2.1 Q.2.1 (P.2.2.associated_of_dvd Q.2.2 hd))
    have hmul : P.1 * (∏ Q ∈ S, Q.1) ∣ A ↔ P.1 ∣ A ∧ productLabel S ∣ A :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd h1 h2⟩
    rw [hmul, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

def labelledFactors {F : Type*} [Field F] (A : F[X]) (hA : A ≠ 0) : Finset (MonicPrime F) :=
  (normalizedFactors A).toFinset.attach.image fun z =>
    let h := (Polynomial.mem_normalizedFactors_iff hA).mp (Multiset.mem_toFinset.mp z.2)
    ⟨z.1, h.2.1, h.1⟩

theorem mem_labelledFactors {F : Type*} [Field F] {A : F[X]} (hA : A ≠ 0) (P : MonicPrime F) :
    P ∈ labelledFactors A hA ↔ P.1 ∈ normalizedFactors A := by
  constructor
  · intro h
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp h
    have he := congrArg Subtype.val hz
    change z.1 = P.1 at he
    rw [← he]
    exact Multiset.mem_toFinset.mp z.2
  · intro h
    let z : (normalizedFactors A).toFinset := ⟨P.1, Multiset.mem_toFinset.mpr h⟩
    exact Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _, Subtype.ext rfl⟩

end
end DswCubicOT.DiagonalPrimeSieveMass

namespace DswCubicOT.OrthogonalPrimeSieve
noncomputable section

open DswCubicOT.DiagonalPrimeSieveMass

def reciprocalPrimeWeight {F : Type*} [Field F] [Fintype F] (P : MonicPrime F) : ℝ :=
  1 / (Fintype.card F : ℝ) ^ P.1.natDegree

end
end DswCubicOT.OrthogonalPrimeSieve

namespace DswCubicOT.DoubleEmptyScaledPrimeSieve
noncomputable section

open DswCubicOT.DiagonalPrimeSieveMass DswCubicOT.OrthogonalPrimeSieve

theorem reciprocalPrimeWeight_lt_one {F : Type*} [Field F] [Fintype F] (P : MonicPrime F) :
    reciprocalPrimeWeight P < 1 := by
  unfold reciprocalPrimeWeight
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hd : 1 ≤ P.1.natDegree := P.2.2.natDegree_pos
  have hpow : (2 : ℝ) ≤ (Fintype.card F : ℝ) ^ P.1.natDegree := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ (Fintype.card F : ℝ) ^ 1 := by gcongr
      _ ≤ (Fintype.card F : ℝ) ^ P.1.natDegree := pow_le_pow_right₀ (by linarith) hd
  rw [div_lt_one (by linarith)]
  linarith

def inverseUnitFactor {F : Type*} [Field F] [Fintype F] (A : F[X]) (hA : A ≠ 0) : ℝ :=
  ∏ P ∈ labelledFactors A hA, 1 / (1 - reciprocalPrimeWeight P)

end
end DswCubicOT.DoubleEmptyScaledPrimeSieve

namespace DswCubicOT.PrimeJetRayMoments
noncomputable section

variable {F : Type*} [Field F] [Fintype F]

def reducedPrimesThrough (I : F[X]) (n : ℕ) : Finset F[X] :=
  (smallPrimes (F := F) n).filter (fun P => IsCoprime I P)

@[simp] theorem mem_reducedPrimesThrough {I P : F[X]} {n : ℕ} :
    P ∈ reducedPrimesThrough I n ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ n ∧ IsCoprime I P := by
  rw [reducedPrimesThrough, Finset.mem_filter, mem_smallPrimes]
  tauto

def rayPrimeValue {A : Type*} [CommRing A] (I : F[X]) {h : ℕ} (χ : RayGroup I h →* A) (P : F[X]) : A :=
  if hP : P.Monic ∧ IsCoprime I P then χ (rayLabel I h ⟨P, hP⟩) else 0

def rayPrimeMoment {A : Type*} [CommRing A] (I : F[X]) {h : ℕ} (χ : RayGroup I h →* A) (m : ℕ) : A :=
  ∑ P ∈ reducedPrimesThrough I m, ∑ k ∈ Finset.range m,
    if (k + 1) * P.natDegree = m then (P.natDegree : A) * rayPrimeValue I χ P ^ (k + 1) else 0

end
end DswCubicOT.PrimeJetRayMoments

namespace DswCubicOT.PrimeJetFixedClass
noncomputable section

def rayCharOfAddChar {G : Type*} [CommGroup G] (ψ : AddChar (Additive G) ℂ) : G →* ℂ where
  toFun a := ψ (Additive.ofMul a)
  map_one' := ψ.map_zero_eq_one
  map_mul' a b := ψ.map_add_eq_mul (Additive.ofMul a) (Additive.ofMul b)

@[simp] theorem rayCharOfAddChar_zero {G : Type*} [CommGroup G] :
    rayCharOfAddChar (0 : AddChar (Additive G) ℂ) = 1 := by
  ext a; rfl

theorem rayCharOfAddChar_eq_one_iff {G : Type*} [CommGroup G] (ψ : AddChar (Additive G) ℂ) :
    rayCharOfAddChar ψ = 1 ↔ ψ = 0 := by
  constructor
  · intro h
    apply DFunLike.ext
    intro a
    change rayCharOfAddChar ψ (Additive.toMul a) = 1
    rw [h, MonoidHom.one_apply]
  · rintro rfl; exact rayCharOfAddChar_zero

theorem sum_rayChars_eq_ite {G : Type*} [CommGroup G] [Fintype G] (x a : G) :
    ∑ ψ : AddChar (Additive G) ℂ, rayCharOfAddChar ψ (x * a⁻¹) =
      if x = a then (Fintype.card G : ℂ) else 0 := by
  change (∑ ψ : AddChar (Additive G) ℂ, ψ (Additive.ofMul (x * a⁻¹))) = _
  rw [AddChar.sum_apply_eq_ite, Fintype.card_additive]
  have hiff : Additive.ofMul (x * a⁻¹) = (0 : Additive G) ↔ x = a := by
    change x * a⁻¹ = 1 ↔ x = a
    exact mul_inv_eq_one
  simp only [hiff]

end
end DswCubicOT.PrimeJetFixedClass

namespace DswCubicOT.PrimeJetProgressionLower
noncomputable section

open DswCubicOT.DiagonalPrimeSieveMass DswCubicOT.OrthogonalPrimeSieve
open DswCubicOT.DoubleEmptyScaledPrimeSieve

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private theorem topGroup_zero_subsingleton : Subsingleton (TopGroup F 0) := by
  refine ⟨fun u v => ?_⟩
  have h1 : ∀ w : TopGroup F 0, w = 1 := fun w => by
    apply Subtype.ext; apply Units.ext
    obtain ⟨p, hp⟩ := residue_surjective ((X : F[X]) ^ (0 + 1)) (w.1 : ResidueRing ((X : F[X]) ^ (0 + 1)))
    have hconst : topConstant (F := F) 0 (w.1 : ResidueRing ((X : F[X]) ^ (0 + 1))) = 1 :=
      congrArg Units.val w.2
    rw [← hp, topConstant_residue] at hconst
    have hdvd : (X : F[X]) ^ (0 + 1) ∣ p - 1 := by simp [X_dvd_iff, hconst]
    have hres : residue ((X : F[X]) ^ (0 + 1)) p = 1 := by
      rw [← map_one (residue ((X : F[X]) ^ (0 + 1)))]
      exact residue_eq_iff.mpr hdvd
    exact hp.symm.trans hres
  rw [h1 u, h1 v]

private theorem card_div_in_box {L : F[X]} (hL : L.Monic) {n : ℕ} (hLn : L.natDegree ≤ n) :
    ((Finset.univ.filter fun x : V F n => L ∣ x.1).card : ℝ) =
      (Fintype.card F : ℝ) ^ (n - L.natDegree) := by
  have hbij :
      (Finset.univ.filter fun x : V F n => L ∣ x.1).card = Fintype.card (V F (n - L.natDegree)) := by
    refine Finset.card_bij (fun (x : V F n) hx => (⟨x.1 /ₘ L, ?_⟩ : V F (n - L.natDegree)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · have hdvd : L ∣ x.1 := (Finset.mem_filter.mp hx).2
      have hmul : L * (x.1 /ₘ L) = x.1 := by
        have h := Polynomial.modByMonic_add_div x.1 L
        have hrem : x.1 %ₘ L = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr hdvd
        rw [hrem, zero_add] at h
        exact h
      exact (mem_box_mul_iff hL.ne_zero).mp (hmul.symm ▸ x.2)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : L * (x₁.1 /ₘ L) = x₁.1 := by
        have h := Polynomial.modByMonic_add_div x₁.1 L
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr (Finset.mem_filter.mp hx₁).2, zero_add] at h
        exact h
      have h2 : L * (x₂.1 /ₘ L) = x₂.1 := by
        have h := Polynomial.modByMonic_add_div x₂.1 L
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hL).mpr (Finset.mem_filter.mp hx₂).2, zero_add] at h
        exact h
      apply Subtype.ext
      have hq : x₁.1 /ₘ L = x₂.1 /ₘ L := congrArg Subtype.val heq
      rw [← h1, ← h2, hq]
    · intro y _
      refine ⟨⟨L * y.1, (mem_box_mul_iff hL.ne_zero).mpr y.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right L y.1⟩, ?_⟩
      apply Subtype.ext
      exact Polynomial.mul_divByMonic_cancel_left y.1 hL
  rw [hbij, card_V, Nat.cast_pow]

theorem card_rayGroup_zero_eq_mul_prod_aux {I : F[X]} (hI : I.Monic) :
    (Nat.card (RayGroup I 0) : ℝ) =
      (Fintype.card F : ℝ) ^ I.natDegree *
        ∏ P ∈ labelledFactors I hI.ne_zero, (1 - reciprocalPrimeWeight P) := by
  have : Subsingleton (TopGroup F 0) := topGroup_zero_subsingleton
  have : Nonempty (TopGroup F 0) := ⟨1⟩
  have hcard_ray : Nat.card (RayGroup I 0) = Fintype.card {x : V F I.natDegree // IsCoprime I x.1} := by
    rw [Nat.card_prod, Nat.card_unique (α := TopGroup F 0), mul_one]
    have e : {x : V F I.natDegree // IsCoprime I x.1} ≃ (ResidueRing I)ˣ :=
      { toFun := fun x => (isUnit_residue_iff.mpr x.2).unit
        invFun := fun u => ⟨(residueEquivBox hI).symm (u : ResidueRing I), by
          have hres : residue I ((residueEquivBox hI).symm (u : ResidueRing I)).1 = (u : ResidueRing I) :=
            (residueEquivBox hI).apply_symm_apply (u : ResidueRing I)
          exact isUnit_residue_iff.mp (hres.symm ▸ u.isUnit)⟩
        left_inv := fun x => by
          apply Subtype.ext
          exact (residueEquivBox hI).symm_apply_apply x.1
        right_inv := fun u => by
          apply Units.ext
          exact (residueEquivBox hI).apply_symm_apply (u : ResidueRing I) }
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr e).symm
  rw [hcard_ray]
  let S := labelledFactors I hI.ne_zero
  have hcop_iff : ∀ x : F[X], IsCoprime I x ↔ ∀ P ∈ S, ¬ P.1 ∣ x := fun x => by
    constructor
    · intro h P hP hPx
      have hPI : P.1 ∣ I := ((Polynomial.mem_normalizedFactors_iff hI.ne_zero).mp
        ((mem_labelledFactors hI.ne_zero P).mp hP)).2.2
      exact P.2.2.not_isUnit (h.isUnit_of_dvd' hPI hPx)
    · intro h
      by_cases hg : IsUnit (EuclideanDomain.gcd I x)
      · exact EuclideanDomain.gcd_isUnit_iff.mp hg
      · exfalso
        have hg_ne0 : EuclideanDomain.gcd I x ≠ 0 := fun h0 =>
          hI.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left I x))
        obtain ⟨r, hr_irred, hr_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hg hg_ne0
        let p : F[X] := normalize r
        have hp_monic : p.Monic := Polynomial.monic_normalize hr_irred.ne_zero
        have hp_irred : Irreducible p := (associated_normalize r).irreducible hr_irred
        have hpI : p ∣ I := (associated_normalize r).dvd_iff_dvd_left.mp
          (dvd_trans hr_dvd (EuclideanDomain.gcd_dvd_left I x))
        have hpx : p ∣ x := (associated_normalize r).dvd_iff_dvd_left.mp
          (dvd_trans hr_dvd (EuclideanDomain.gcd_dvd_right I x))
        have hmem : (⟨p, hp_monic, hp_irred⟩ : MonicPrime F) ∈ S :=
          (mem_labelledFactors hI.ne_zero _).mpr
            ((Polynomial.mem_normalizedFactors_iff hI.ne_zero).mpr ⟨hp_irred, hp_monic, hpI⟩)
        exact h _ hmem hpx
  have hsum_eq : (Fintype.card {x : V F I.natDegree // IsCoprime I x.1} : ℝ) =
      ∑ x : V F I.natDegree, ∏ P ∈ S, (1 - if P.1 ∣ x.1 then (1 : ℝ) else 0) := by
    rw [Fintype.card_subtype, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : IsCoprime I x.1
    · rw [if_pos hx]
      symm
      exact Finset.prod_eq_one fun P hP => by rw [if_neg ((hcop_iff x.1).mp hx P hP), sub_zero]
    · rw [if_neg hx]
      symm
      have hx' : ∃ P ∈ S, P.1 ∣ x.1 := by
        by_contra hnone; push_neg at hnone
        exact hx ((hcop_iff x.1).mpr hnone)
      obtain ⟨P, hP, hPx⟩ := hx'
      exact Finset.prod_eq_zero hP (by rw [if_pos hPx, sub_self])
  rw [hsum_eq]
  have hexpand : ∀ x : V F I.natDegree,
      (∏ P ∈ S, (1 - if P.1 ∣ x.1 then (1 : ℝ) else 0)) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * (if productLabel T ∣ x.1 then (1 : ℝ) else 0) := by
    intro x
    have h1 := Finset.prod_add (fun P : MonicPrime F => -(if P.1 ∣ x.1 then (1 : ℝ) else 0)) (fun _ => (1 : ℝ)) S
    simp only [Finset.prod_const_one, mul_one] at h1
    have h2 : (∏ P ∈ S, (1 - if P.1 ∣ x.1 then (1 : ℝ) else 0)) =
        ∏ P ∈ S, (-(if P.1 ∣ x.1 then (1 : ℝ) else 0) + 1) :=
      Finset.prod_congr rfl fun P _ => by ring
    rw [h2, h1]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_neg]
    congr 1
    by_cases hT : productLabel T ∣ x.1
    · rw [if_pos hT]
      exact Finset.prod_eq_one fun P hP => if_pos ((primeSubset_prod_dvd_iff T x.1).mp hT P hP)
    · rw [if_neg hT]
      have hne : ∃ P ∈ T, ¬ P.1 ∣ x.1 := by
        by_contra hall; push_neg at hall
        exact hT ((primeSubset_prod_dvd_iff T x.1).mpr hall)
      obtain ⟨P, hP, hPx⟩ := hne
      exact Finset.prod_eq_zero hP (if_neg hPx)
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hterm : ∀ T ∈ S.powerset,
      (∑ x : V F I.natDegree, (-1 : ℝ) ^ T.card * (if productLabel T ∣ x.1 then (1 : ℝ) else 0)) =
      (Fintype.card F : ℝ) ^ I.natDegree * ∏ P ∈ T, (-reciprocalPrimeWeight P) := by
    intro T hT
    rw [← Finset.mul_sum, Finset.sum_boole]
    have hLm : (productLabel T).Monic := productLabel_monic T
    have hLI : productLabel T ∣ I := (primeSubset_prod_dvd_iff T I).mpr fun P hP =>
      ((Polynomial.mem_normalizedFactors_iff hI.ne_zero).mp
        ((mem_labelledFactors hI.ne_zero P).mp (Finset.mem_powerset.mp hT hP))).2.2
    have hLe : (productLabel T).natDegree ≤ I.natDegree := Polynomial.natDegree_le_of_dvd hLI hI.ne_zero
    rw [card_div_in_box hLm hLe, Finset.prod_neg]
    have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hprod_eq : (∏ P ∈ T, reciprocalPrimeWeight P) =
        1 / (Fintype.card F : ℝ) ^ (productLabel T).natDegree := by
      simp only [reciprocalPrimeWeight, Finset.prod_div_distrib, Finset.prod_const_one,
        Finset.prod_pow_eq_pow_sum, productLabel_natDegree]
    rw [hprod_eq, mul_left_comm]
    congr 1
    rw [mul_one_div, eq_div_iff (pow_ne_zero _ hq0), ← pow_add, Nat.sub_add_cancel hLe]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have h3 := Finset.prod_add (fun P : MonicPrime F => -reciprocalPrimeWeight P) (fun _ => (1 : ℝ)) S
  simp only [Finset.prod_const_one, mul_one] at h3
  rw [← h3]
  exact Finset.prod_congr rfl fun P _ => by ring

theorem ray_card_mul_inverseUnitFactor {I : F[X]} (hI : I.Monic) :
    (Nat.card (RayGroup I 0) : ℝ) * inverseUnitFactor I hI.ne_zero =
      (Fintype.card F : ℝ) ^ I.natDegree := by
  rw [card_rayGroup_zero_eq_mul_prod_aux hI, inverseUnitFactor, Finset.prod_div_distrib,
    Finset.prod_const_one, mul_assoc, mul_one_div_cancel, mul_one]
  exact (Finset.prod_pos fun P _ => sub_pos.mpr (reciprocalPrimeWeight_lt_one P)).ne'

end
end DswCubicOT.PrimeJetProgressionLower

namespace DswCubicOT.HayesBridge
noncomputable section

open DswCubicOT.PrimeJetRayLabels DswCubicOT.PrimeJetRayMoments DswCubicOT.PrimeJetFixedClass
open FqMonicThree.Jet FqMonicThree.TrueL FqMonicThree.TracePolynomial

private theorem topGroup_zero_eq_one' {F : Type} [Field F] (u : TopGroup F 0) : u = 1 := by
  apply Subtype.ext; apply Units.ext
  obtain ⟨p, hp⟩ := residue_surjective ((X : F[X]) ^ (0 + 1)) (u.1 : ResidueRing ((X : F[X]) ^ (0 + 1)))
  have hconst : topConstant (F := F) 0 (u.1 : ResidueRing ((X : F[X]) ^ (0 + 1))) = 1 :=
    congrArg Units.val u.2
  rw [← hp, topConstant_residue] at hconst
  have hdvd : (X : F[X]) ^ (0 + 1) ∣ p - 1 := by simp [X_dvd_iff, hconst]
  have hres : residue ((X : F[X]) ^ (0 + 1)) p = 1 := by
    rw [← map_one (residue ((X : F[X]) ^ (0 + 1)))]
    exact residue_eq_iff.mpr hdvd
  exact hp.symm.trans hres

/-- Unconditional Weil-RH bound for `rayPrimeMoment` at `h = 0`, proved directly from
`OddGoldbach.mixed_root_bound` (already verified in `Conjectures.Goldbach.FfsumOdd.RoughTools`). -/
theorem norm_rayPrimeMoment_le_of_mixed_root_bound {F : Type} [Field F] [Fintype F]
    {Q : F[X]} (hQm : Q.Monic) {j : ℕ} (hjpos : 0 < j)
    {ψ : AddChar (Additive (RayGroup Q 0)) ℂ} (hψ : ψ ≠ 0) :
    ‖rayPrimeMoment Q (rayCharOfAddChar (G := RayGroup Q 0) ψ) j‖ ≤
      (Q.natDegree : ℝ) * (Real.sqrt (Fintype.card F : ℝ)) ^ j := by
  let _ : DecidableEq F := Classical.decEq F
  have : Fintype (RayGroup Q 0) := rayGroupFintype hQm 0
  let χ : RayGroup Q 0 →* ℂ := rayCharOfAddChar (G := RayGroup Q 0) ψ
  have hχne : χ ≠ 1 := mt (rayCharOfAddChar_eq_one_iff (G := RayGroup Q 0) ψ).mp hψ
  have hχ_ne0 : ∀ g : RayGroup Q 0, χ g ≠ 0 := fun g => by
    intro h0
    have hnorm : ‖χ g‖ = 1 := ψ.norm_apply (Additive.ofMul g)
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  -- Lift `χ` to a `ℂˣ`-valued character on `(AdjoinRoot Q)ˣ × unitsAt F 0`.
  -- Note `AdjoinRoot Q` is definitionally `F[X] ⧸ Ideal.span {Q} = ResidueRing Q`!
  let χ' : ((AdjoinRoot Q)ˣ × unitsAt F 0) →* ℂˣ :=
    { toFun := fun u => Units.mk0 (χ (u.1, 1)) (hχ_ne0 (u.1, 1))
      map_one' := by
        apply Units.ext
        change χ (1, 1) = 1
        exact χ.map_one
      map_mul' := fun a b => by
        apply Units.ext
        show χ (a.1 * b.1, (1 : TopGroup F 0)) = χ (a.1, (1 : TopGroup F 0)) * χ (b.1, (1 : TopGroup F 0))
        rw [← χ.map_mul]
        congr 1
        exact Prod.ext rfl (mul_one (1 : TopGroup F 0)).symm }
  have hχ'ne : χ' ≠ 1 := by
    intro h1
    apply hχne
    ext g
    have hg : g = (g.1, 1) := Prod.ext rfl (topGroup_zero_eq_one' g.2)
    rw [hg]
    have hval := congrArg (fun f : ((AdjoinRoot Q)ˣ × unitsAt F 0) →* ℂˣ => (f (g.1, 1) : ℂ)) h1
    simpa [χ'] using hval
  have hbound := OddGoldbach.mixed_root_bound F Q hQm 0 j hjpos χ' hχ'ne
  -- Identify `rayPrimeMoment Q χ j` with `mixedLambdaAt F Q 0 j χ'`.
  have heq : rayPrimeMoment Q χ j = mixedLambdaAt F Q 0 j χ' := by
    unfold rayPrimeMoment mixedLambdaAt
    -- For any `p ∈ goodDegree F Q j`, `polyMangoldt F p.1` is nonzero iff `p.1 = P^(k+1)` for unique `(P, k)`.
    have hχ_match : ∀ (f : F[X]) (hf : f.Monic) (hc : IsCoprime Q f),
        rayPrimeValue Q χ f = (χ' (mixedRayAt F 0 Q ⟨f, hf, hc.symm⟩) : ℂ) := by
      intro f hf hc
      unfold rayPrimeValue
      rw [dif_pos ⟨hf, hc⟩]
      change χ (rayLabel Q 0 ⟨f, hf, hc⟩) = χ (residueUnit F f Q hc.symm, 1)
      congr 1
      apply Prod.ext
      · apply Units.ext
        change residue Q f = AdjoinRoot.mk Q f
        rfl
      · exact topGroup_zero_eq_one' _
    -- Rewrite the RHS as a sum over `p ∈ goodDegree F Q j` with `IsMonicPrimePower F p.1`.
    have hrhs :
        (∑ p ∈ goodDegree F Q j, (polyMangoldt F p.1 : ℂ) * (χ' (mixedRayAt F 0 Q p) : ℂ)) =
        ∑ p ∈ (goodDegree F Q j).filter (fun p => IsMonicPrimePower F p.1),
          (polyMangoldt F p.1 : ℂ) * (χ' (mixedRayAt F 0 Q p) : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : IsMonicPrimePower F p.1
      · rw [if_pos hp]
      · rw [ite_eq_right hp]
        have hz : polyMangoldt F p.1 = 0 := by
          by_contra hne
          exact hp ((polyMangoldt_ne_zero_iff p.1).mp hne)
        simp [hz]
    rw [hrhs]
    -- Rewrite the LHS as a sum over the filtered sigma finset of `(P, k)`.
    let T := ((reducedPrimesThrough Q j).sigma fun _ => Finset.range j).filter
      fun pk => (pk.2 + 1) * pk.1.natDegree = j
    have hlhs :
        (∑ P ∈ reducedPrimesThrough Q j, ∑ k ∈ Finset.range j,
          if (k + 1) * P.natDegree = j then (P.natDegree : ℂ) * rayPrimeValue Q χ P ^ (k + 1) else 0) =
        ∑ pk ∈ T, (pk.1.natDegree : ℂ) * rayPrimeValue Q χ pk.1 ^ (pk.2 + 1) := by
      rw [Finset.sum_filter, Finset.sum_sigma]
    rw [hlhs]
    refine Finset.sum_bij (fun pk hpk =>
      let hmem := Finset.mem_filter.mp hpk
      let hP := mem_reducedPrimesThrough.mp (Finset.mem_sigma.mp hmem.1).1
      ⟨pk.1 ^ (pk.2 + 1), hP.1.pow _, hP.2.2.2.symm.pow_left⟩) ?_ ?_ ?_ ?_
    · intro pk hpk
      have hmem := Finset.mem_filter.mp hpk
      have hP := mem_reducedPrimesThrough.mp (Finset.mem_sigma.mp hmem.1).1
      have hdeg : (pk.1 ^ (pk.2 + 1)).natDegree = j := by
        rw [Polynomial.natDegree_pow, hmem.2]
      refine Finset.mem_filter.mpr ⟨?_, ⟨pk.1, hP.1, hP.2.1, pk.2 + 1, Nat.succ_pos _, rfl⟩⟩
      exact (mem_goodDegree_iff F Q j _).mpr hdeg
    · intro pk₁ hpk₁ pk₂ hpk₂ heq'
      have h1 := Finset.mem_filter.mp hpk₁
      have h2 := Finset.mem_filter.mp hpk₂
      have hP1 := mem_reducedPrimesThrough.mp (Finset.mem_sigma.mp h1.1).1
      have hP2 := mem_reducedPrimesThrough.mp (Finset.mem_sigma.mp h2.1).1
      have hpow : pk₁.1 ^ (pk₁.2 + 1) = pk₂.1 ^ (pk₂.2 + 1) := congrArg Subtype.val heq'
      have hp_eq : pk₁.1 = pk₂.1 :=
        monicIrred_eq_of_pow_eq hP1.1 hP1.2.1 hP2.1 hP2.2.1 (Nat.succ_pos _) hpow
      have hk_eq : pk₁.2 = pk₂.2 := by
        have hdeg1 := h1.2
        have hdeg2 := h2.2
        rw [hp_eq] at hdeg1
        have hmul : (pk₁.2 + 1) * pk₂.1.natDegree = (pk₂.2 + 1) * pk₂.1.natDegree := hdeg1.trans hdeg2.symm
        have hpos : 0 < pk₂.1.natDegree := hP2.2.1.natDegree_pos
        have := Nat.eq_of_mul_eq_mul_right hpos hmul
        omega
      cases pk₁; cases pk₂
      simp only at hp_eq hk_eq
      subst hp_eq; subst hk_eq; rfl
    · intro p hp
      obtain ⟨hpg, P, hPm, hPi, e, hepos, hpeq⟩ := Finset.mem_filter.mp hp
      have hdegj : p.1.natDegree = j := (mem_goodDegree_iff F Q j p).mp hpg
      have hmul : e * P.natDegree = j := by rw [← Polynomial.natDegree_pow, ← hpeq, hdegj]
      have hPpos : 0 < P.natDegree := hPi.natDegree_pos
      have hPle : P.natDegree ≤ j := by
        have : 1 * P.natDegree ≤ e * P.natDegree := Nat.mul_le_mul_right _ hepos
        omega
      have he_le : e ≤ j := by
        have : e * 1 ≤ e * P.natDegree := Nat.mul_le_mul_left _ hPpos
        omega
      have hcopQP : IsCoprime Q P := by
        have hcop_pow : IsCoprime Q (P ^ e) := hpeq ▸ p.2.2.symm
        have hmul_pow : P ^ e = P * P ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel hepos]
        rw [hmul_pow] at hcop_pow
        exact hcop_pow.of_mul_right_left
      refine ⟨⟨P, e - 1⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, Finset.mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
        · exact mem_reducedPrimesThrough.mpr ⟨hPm, hPi, hPle, hcopQP⟩
        · dsimp only; rw [Nat.sub_add_cancel hepos]; exact hmul
      · apply Subtype.ext
        change P ^ (e - 1 + 1) = p.1
        rw [Nat.sub_add_cancel hepos, hpeq]
    · intro pk hpk
      have hmem := Finset.mem_filter.mp hpk
      have hP := mem_reducedPrimesThrough.mp (Finset.mem_sigma.mp hmem.1).1
      rw [polyMangoldt_eq_of_pow hP.1 hP.2.1 (Nat.succ_pos _)]
      congr 1
      have hpow_val : rayPrimeValue Q χ (pk.1 ^ (pk.2 + 1)) = rayPrimeValue Q χ pk.1 ^ (pk.2 + 1) := by
        unfold rayPrimeValue
        rw [dite_eq_left ⟨hP.1.pow _, hP.2.2.2.pow_right⟩, dite_eq_left ⟨hP.1, hP.2.2.2⟩]
        change χ (rayLabel Q 0 (⟨pk.1, hP.1, hP.2.2.2⟩ ^ (pk.2 + 1))) = _
        rw [map_pow, map_pow]
      rw [← hpow_val]
      exact hχ_match (pk.1 ^ (pk.2 + 1)) (hP.1.pow _) (hP.2.2.2.pow_right)
  rw [heq]
  have h1 : ((Q.natDegree + 0 - 1 : ℕ) : ℝ) ≤ (Q.natDegree : ℝ) := by
    exact_mod_cast Nat.sub_le Q.natDegree 1
  have h2 : Real.sqrt ((Fintype.card F : ℝ) ^ j) = (Real.sqrt (Fintype.card F : ℝ)) ^ j := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
  calc
    ‖mixedLambdaAt F Q 0 j χ'‖
      ≤ ((Q.natDegree + 0 - 1 : ℕ) : ℝ) * Real.sqrt ((Fintype.card F : ℝ) ^ j) := hbound
    _ ≤ (Q.natDegree : ℝ) * (Real.sqrt (Fintype.card F : ℝ)) ^ j := by
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (Real.sqrt_nonneg _) _)

end
end DswCubicOT.HayesBridge
