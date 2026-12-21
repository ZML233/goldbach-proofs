import Conjectures.TwinPrimes.F3bgcPureOneDimExpChowlaAllF3k.Variance

/-
SPDX-License-Identifier: Apache-2.0
Local Fourier transforms and the broad range of the short-box estimate.
Adapted for finite fields of characteristic three from the Goldbach-Proofs
contributors' F3ChowlaSmallSlopeLinearFormsAndGcdStripping proof.
-/

namespace PureThree
variable {𝕂 : Type} [Field 𝕂] [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3]

namespace Chowla02
open Polynomial Finset

noncomputable def crtAverage (B : (Polynomial 𝕂)) (f : (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) : ℂ :=
  ((Fintype.card 𝕂 : ℂ)^(4*B.natDegree))⁻¹ * ∑ x ∈ basisBox (𝕂 := 𝕂) (2*B.natDegree),
    ∑ y ∈ basisBox (𝕂 := 𝕂) (2*B.natDegree), f x y

def CrtPeriodic (P : (Polynomial 𝕂)) (f : (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) : Prop :=
  ∀ x y x' y' : (Polynomial 𝕂), P^2 ∣ x-x' → P^2 ∣ y-y' → f x y = f x' y'

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {P Q : (Polynomial 𝕂)}

omit [CharP 𝕂 3] in
theorem crt_sum_mul (hP : P.Monic) (hQ : Q.Monic) (hc : IsCoprime P Q)
    (f g : (Polynomial 𝕂) → ℂ)
    (hf : ∀ x y : (Polynomial 𝕂), P^2 ∣ x-y → f x = f y)
    (hg : ∀ x y : (Polynomial 𝕂), Q^2 ∣ x-y → g x = g y) :
    (∑ x ∈ basisBox (𝕂 := 𝕂) (2*(P*Q).natDegree), f x * g x) =
      (∑ x ∈ basisBox (𝕂 := 𝕂) (2*P.natDegree), f x) * (∑ x ∈ basisBox (𝕂 := 𝕂) (2*Q.natDegree), g x) := by
  let M := basisBox (𝕂 := 𝕂) (2*(P*Q).natDegree)
  let ρ (x : (Polynomial 𝕂)) := (x %ₘ (P^2), x %ₘ (Q^2))
  have hd {A : (Polynomial 𝕂)} (ha : A.Monic) (x y : (Polynomial 𝕂))
      (he : x %ₘ (A^2) = y %ₘ (A^2)) : A^2 ∣ x-y := by
    rw [← modByMonic_eq_zero_iff_dvd (ha.pow 2), sub_modByMonic, he, sub_self]
  have hi : Set.InjOn ρ (↑M : Set (Polynomial 𝕂)) := by
    intro x hx y hy he
    have hc' : IsCoprime (P^2) (Q^2) := hc.pow_left.pow_right
    have hdiv := hc'.mul_dvd (hd hP x y (congrArg Prod.fst he))
      (hd hQ x y (congrArg Prod.snd he))
    rw [← mul_pow] at hdiv
    apply sub_eq_zero.mp
    by_contra hn
    have hlow := natDegree_le_of_dvd hdiv hn
    rw [natDegree_pow] at hlow
    have hhi := (natDegree_lt_iff_degree_lt hn).mpr
      ((degree_sub_le x y).trans_lt (max_lt ((basisBox_mem _ _).mp hx) ((basisBox_mem _ _).mp hy)))
    exact hhi.not_ge hlow
  have hm {A : (Polynomial 𝕂)} (ha : A.Monic) (x : (Polynomial 𝕂)) :
      x %ₘ (A^2) ∈ basisBox (𝕂 := 𝕂) (2*A.natDegree) := by
    rw [basisBox_mem, ← ha.natDegree_pow, ← degree_eq_natDegree (ha.pow 2).ne_zero]
    exact degree_modByMonic_lt _ (ha.pow 2)
  have hi' : M.image ρ = basisBox (𝕂 := 𝕂) (2*P.natDegree) ×ˢ basisBox (𝕂 := 𝕂) (2*Q.natDegree) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨hm hP x, hm hQ x⟩
    · rw [card_image_of_injOn hi, card_product]
      unfold M
      rw [basisBox_card, basisBox_card, basisBox_card, natDegree_mul hP.ne_zero hQ.ne_zero,
        mul_add, pow_add]
  calc
    _ = ∑ z ∈ M.image ρ, f z.1 * g z.2 := by
      rw [sum_image hi]
      refine sum_congr rfl fun x _ => ?_
      exact congrArg₂ (· * ·) (hf _ _ (dvd_modByMonic_sub x (P^2))).symm
        (hg _ _ (dvd_modByMonic_sub x (Q^2))).symm
    _ = _ := by rw [hi',sum_product,sum_mul]; simp only [mul_sum]

theorem crtAverage_mul (hP : P.Monic) (hQ : Q.Monic) (hc : IsCoprime P Q)
    (f g : (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (hf : CrtPeriodic P f) (hg : CrtPeriodic Q g) :
    crtAverage (P*Q) (fun x y => f x y * g x y) = crtAverage P f * crtAverage Q g := by
  have hi (x : (Polynomial 𝕂)) := crt_sum_mul hP hQ hc (f x) (g x)
    (fun y z h => hf x y x z (by simp) h) (fun y z h => hg x y x z (by simp) h)
  have ho := crt_sum_mul hP hQ hc
    (fun x => ∑ y ∈ basisBox (𝕂 := 𝕂) (2*P.natDegree), f x y)
    (fun x => ∑ y ∈ basisBox (𝕂 := 𝕂) (2*Q.natDegree), g x y)
    (fun x z h => sum_congr rfl fun y _ => hf x y z y h (by simp))
    (fun x z h => sum_congr rfl fun y _ => hg x y z y h (by simp))
  unfold crtAverage
  simp_rw [hi]
  rw [ho, natDegree_mul hP.ne_zero hQ.ne_zero, mul_add, pow_add, mul_inv_rev]
  ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem CrtPeriodic.prod {S : Finset (Polynomial 𝕂)} (f : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ)
    (hf : ∀ P ∈ S, CrtPeriodic P (f P)) :
    CrtPeriodic (∏ P ∈ S, P) (fun x y => ∏ P ∈ S, f P x y) := by
  intro x y x' y' hx hy
  refine prod_congr rfl fun P hP => ?_
  have hd : P^2 ∣ (∏ Q ∈ S, Q)^2 := pow_dvd_pow_of_dvd (dvd_prod_of_mem (fun Q => Q) hP) 2
  exact hf P hP x y x' y' (hd.trans hx) (hd.trans hy)

theorem crtAverage_prod {S : Finset (Polynomial 𝕂)} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (f : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (hf : ∀ P ∈ S, CrtPeriodic P (f P)) :
    crtAverage (∏ P ∈ S, P) (fun x y => ∏ P ∈ S, f P x y) =
      ∏ P ∈ S, crtAverage P (f P) := by
  induction S using Finset.induction_on with
  | empty => simp [crtAverage, basisBox_card]
  | @insert P S hp ih =>
    have hP := hS P (mem_insert_self _ _)
    have hs (Q : (Polynomial 𝕂)) (hq : Q ∈ S) := hS Q (mem_insert_of_mem hq)
    have ht (Q : (Polynomial 𝕂)) (hq : Q ∈ S) := hf Q (mem_insert_of_mem hq)
    have hm : (∏ Q ∈ S, Q).Monic := monic_prod_of_monic S _ fun Q hq => (hs Q hq).1
    have hc : IsCoprime P (∏ Q ∈ S, Q) := by
      refine IsCoprime.prod_right fun Q hq => hP.2.coprime_iff_not_dvd.mpr ?_
      intro hd
      have he := eq_of_monic_of_associated hP.1 (hs Q hq).1
        (hP.2.associated_of_dvd (hs Q hq).2 hd)
      exact hp (he.symm ▸ hq)
    simp only [prod_insert hp]
    rw [crtAverage_mul hP.1 hm hc (f P) _ (hf P (mem_insert_self _ _)) (CrtPeriodic.prod f ht),
      ih hs ht]

end Chowla02

namespace Chowla02
open Polynomial Finset

variable {P : (Polynomial 𝕂)}

noncomputable abbrev crtField (hP : P.Monic) : Fintype (AdjoinRoot P) :=
  Fintype.ofEquiv (Fin P.natDegree → 𝕂) (AdjoinRoot.powerBasisAux' hP).equivFun.toEquiv.symm

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem crtField_card (hP : P.Monic) [Fintype (AdjoinRoot P)] :
    Fintype.card (AdjoinRoot P) = (Fintype.card 𝕂) ^ P.natDegree := by
  rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' hP).equivFun.toEquiv,
    Fintype.card_fun, Fintype.card_fin]

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem crtSeparable (hp : Irreducible P) : IsCoprime P (derivative P) :=
  PerfectField.separable_of_irreducible hp

theorem crtJet_bijective (hP : P.Monic) (hd : IsCoprime P (derivative P))
    [Fintype (AdjoinRoot P)] :
    Function.Bijective (fun x : Polynomial.degreeLT 𝕂 (2*P.natDegree) =>
      (AdjoinRoot.mk P x.val, AdjoinRoot.mk P (derivative x.val))) := by
  let _ := boxFintype (𝕂 := 𝕂) (2*P.natDegree)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y he
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp he
    have hs : P^2 ∣ x.val - y.val := by
      rw [← jet_zero_iff_sq hd, map_sub]
      exact ⟨AdjoinRoot.mk_eq_mk.mp h₁, AdjoinRoot.mk_eq_mk.mp h₂⟩
    have h := (oneJet_zero_iff hP hd _).mpr hs
    rw [map_sub, sub_eq_zero] at h
    exact oneJet_inj hP hd le_rfl h
  · rw [degreeLT_card_three, Fintype.card_prod, crtField_card hP, ← pow_add, two_mul]

theorem crtJet_sum (hP : P.Monic) (hd : IsCoprime P (derivative P))
    [Fintype (AdjoinRoot P)] (f : AdjoinRoot P → AdjoinRoot P → ℂ) :
    (∑ x ∈ basisBox (𝕂 := 𝕂) (2*P.natDegree), f (AdjoinRoot.mk P x) (AdjoinRoot.mk P (derivative x))) =
      ∑ a, ∑ c, f a c := by
  let _ := boxFintype (𝕂 := 𝕂) (2*P.natDegree)
  let e := Equiv.ofBijective _ (crtJet_bijective hP hd)
  rw [basisBox_sum]
  exact (e.sum_comp (fun z => f z.1 z.2)).trans (Fintype.sum_prod_type _)

end Chowla02

namespace Chowla02
open Polynomial Finset

variable {P : (Polynomial 𝕂)}

theorem crtFour (hP : P.Monic) (hi : Irreducible P) [Fintype (AdjoinRoot P)]
    (f : AdjoinRoot P → AdjoinRoot P → AdjoinRoot P → AdjoinRoot P → ℂ) :
    crtAverage P (fun x y => f (AdjoinRoot.mk P x) (AdjoinRoot.mk P y)
      (AdjoinRoot.mk P (derivative x)) (AdjoinRoot.mk P (derivative y))) =
      ((Fintype.card 𝕂 : ℂ)^(4*P.natDegree))⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  have hd := crtSeparable hi
  rw [crtAverage, crtJet_sum hP hd (fun a c => ∑ y ∈ basisBox (𝕂 := 𝕂) (2*P.natDegree),
    f a (AdjoinRoot.mk P y) c (AdjoinRoot.mk P (derivative y)))]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = ∑ c, ∑ b, ∑ d, f a b c d :=
      sum_congr rfl fun c _ => crtJet_sum hP hd (fun b d => f a b c d)
    _ = _ := sum_comm

theorem crtFour_periodic (hi : Irreducible P)
    (f : AdjoinRoot P → AdjoinRoot P → AdjoinRoot P → AdjoinRoot P → ℂ) :
    CrtPeriodic P (fun x y => f (AdjoinRoot.mk P x) (AdjoinRoot.mk P y)
      (AdjoinRoot.mk P (derivative x)) (AdjoinRoot.mk P (derivative y))) := by
  intro x y x' y' hx hy
  rw [← jet_zero_iff_sq (crtSeparable hi), map_sub] at hx hy
  simp only [AdjoinRoot.mk_eq_mk.mpr hx.1, AdjoinRoot.mk_eq_mk.mpr hy.1,
    AdjoinRoot.mk_eq_mk.mpr hx.2, AdjoinRoot.mk_eq_mk.mpr hy.2]

theorem crtFour_norm (hP : P.Monic) [Fintype (AdjoinRoot P)] {z : ℂ} {L : ℝ}
    (hz : ‖z‖ ≤ L * (Fintype.card (AdjoinRoot P) : ℝ)^2) :
    ‖((Fintype.card 𝕂 : ℂ)^(4*P.natDegree))⁻¹ * z‖ * (Fintype.card 𝕂 : ℝ)^(2*P.natDegree) ≤ L := by
  rw [crtField_card hP, Nat.cast_pow, ← pow_mul, mul_comm P.natDegree 2] at hz
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_assoc,
    inv_mul_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans_eq ?_
  rw [mul_assoc, ← pow_add, show 2*P.natDegree + 2*P.natDegree = 4*P.natDegree by omega,
    mul_comm]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {S : Finset (Polynomial 𝕂)} {P Q : (Polynomial 𝕂)}

noncomputable def crtCof (S : Finset (Polynomial 𝕂)) (P : (Polynomial 𝕂)) : (Polynomial 𝕂) := ∏ Q ∈ S.erase P, Q

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem crtCof_mul (hP : P ∈ S) : P*crtCof S P = ∏ Q ∈ S, Q :=
  mul_prod_erase S (fun Q => Q) hP

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem crtCof_monic (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (P : (Polynomial 𝕂)) :
    (crtCof S P).Monic :=
  monic_prod_of_monic _ _ (fun Q hQ => (hS Q (mem_of_mem_erase hQ)).1)

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
private theorem crt_prime_coprime (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hP : P ∈ S) (hQ : Q ∈ S) (hne : P ≠ Q) : IsCoprime P Q := by
  obtain ⟨hpm,hpi⟩ := hS P hP
  obtain ⟨hqm,hqi⟩ := hS Q hQ
  apply hpi.coprime_iff_not_dvd.mpr
  exact fun hd => hne (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi hd))

theorem crtCof_coprime (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hP : P ∈ S) :
    IsCoprime P (crtCof S P) := by
  refine IsCoprime.prod_right (fun Q hQ => ?_)
  exact crt_prime_coprime hS hP (mem_of_mem_erase hQ) (mem_erase.mp hQ).1.symm

theorem crtCof_sum_dvd (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) {k : ℕ} {J : (Polynomial 𝕂) → (Polynomial 𝕂)}
    (hJ : ∀ P ∈ S, P^k ∣ (crtCof S P)^k * J P - 1) :
    (∏ P ∈ S, P)^k ∣ (∑ P ∈ S, (crtCof S P)^k * J P) - 1 := by
  rw [← prod_pow]
  refine Finset.prod_dvd_of_coprime
    (fun _ hp _ hq hn => (crt_prime_coprime hS hp hq hn).pow_left.pow_right) ?_
  intro P hP
  rw [← add_sum_erase S _ hP, add_sub_right_comm]
  refine dvd_add (hJ P hP) (Finset.dvd_sum fun Q hQ => ?_)
  have hd : P ∣ crtCof S Q :=
    dvd_prod_of_mem (fun x => x) (mem_erase.mpr ⟨(mem_erase.mp hQ).1.symm, hP⟩)
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd k) _

theorem crtResidue_of (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) {k : ℕ} {J : (Polynomial 𝕂) → (Polynomial 𝕂)}
    (hJ : ∀ P ∈ S, P^k ∣ (crtCof S P)^k * J P - 1) (x : (Polynomial 𝕂)) :
    res3 ((∏ P ∈ S, P)^k) x = ∑ P ∈ S, res3 (P^k) (J P*x) := by
  let B := ∏ P ∈ S, P
  have hb : B.Monic := monic_prod_of_monic S _ (fun P hp => (hS P hp).1)
  let f : (Polynomial 𝕂) →+ 𝕂 :=
    { toFun := res3 (B^k)
      map_zero' := res3_zero _
      map_add' := res3_add _ }
  let T (P : (Polynomial 𝕂)) := (crtCof S P)^k * J P * x
  calc
    _ = f (∑ P ∈ S, T P) := by
      symm
      apply res3_congr (hb.pow k)
      have hd := dvd_mul_of_dvd_left (crtCof_sum_dvd hS hJ) x
      rwa [sub_mul, one_mul, sum_mul] at hd
    _ = ∑ P ∈ S, f (T P) := map_sum f T S
    _ = _ := by
      refine sum_congr rfl (fun P hp => ?_)
      change res3 ((∏ Q ∈ S, Q)^k) ((crtCof S P)^k * J P * x) = _
      rw [← crtCof_mul hp, mul_pow, mul_assoc]
      exact res3_scale ((hS P hp).1.pow k) ((crtCof_monic hS P).pow k) _

theorem crtResidue (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (k : ℕ) :
    ∃ J : (Polynomial 𝕂) → (Polynomial 𝕂), (∀ P ∈ S, P^k ∣ (crtCof S P)^k * J P - 1) ∧
      ∀ x : (Polynomial 𝕂), res3 ((∏ P ∈ S, P)^k) x = ∑ P ∈ S, res3 (P^k) (J P*x) := by
  have hex (P : (Polynomial 𝕂)) : ∃ j : (Polynomial 𝕂), P ∈ S → P^k ∣ (crtCof S P)^k * j - 1 := by
    by_cases hp : P ∈ S
    · have hc : IsCoprime (P^k) ((crtCof S P)^k) :=
        (crtCof_coprime hS hp).pow_left.pow_right
      obtain ⟨u,j,he⟩ := hc
      refine ⟨j, fun _ => ⟨-u, ?_⟩⟩
      rw [← he]
      ring
    exact ⟨0, fun h => (hp h).elim⟩
  let J (P : (Polynomial 𝕂)) := Classical.choose (hex P)
  have hJ (P : (Polynomial 𝕂)) (hp : P ∈ S) : P^k ∣ (crtCof S P)^k * J P - 1 :=
    Classical.choose_spec (hex P) hp
  exact ⟨J,hJ,crtResidue_of hS hJ⟩

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {I J : Finset (Polynomial 𝕂)} {P : (Polynomial 𝕂)}

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem crtCof_inter (hp : P ∈ I ∩ J) :
    crtCof I P = crtCof (I ∩ J) P * (∏ Q ∈ I \ J, Q) := by
  have hd : Disjoint ((I ∩ J).erase P) (I \ J) := by
    exact disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp h').2 (mem_inter.mp (mem_of_mem_erase h)).2
  have he : I.erase P = (I ∩ J).erase P ∪ (I \ J) := by
    ext Q
    by_cases h : Q = P
    · subst Q
      simp [(mem_inter.mp hp).2]
    by_cases hQ : Q ∈ J <;> simp [h, hQ]
  unfold crtCof
  rw [he, prod_union hd]

theorem crtCof_inter_right (hp : P ∈ I ∩ J) :
    crtCof J P = crtCof (I ∩ J) P * (∏ Q ∈ J \ I, Q) := by
  rw [inter_comm] at hp ⊢
  exact crtCof_inter hp

variable {K : Type*} [Field K] {U Y : (Polynomial 𝕂)}

end Chowla02

namespace Chowla02

open Finset Polynomial
open scoped Classical

noncomputable def crtTwist (B ξ ζ x y : (Polynomial 𝕂)) : ℂ :=
  (standard 𝕂) (-(res3 (B^2) (ξ*x) + res3 (B^2) (ζ*y)))

variable {B : (Polynomial 𝕂)}

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem crtTwist_periodic (hB : B.Monic) (ξ ζ : (Polynomial 𝕂)) :
    CrtPeriodic B (crtTwist B ξ ζ) := by
  intro x y x' y' hx hy
  unfold crtTwist
  rw [res3_congr (f := ξ*x) (g := ξ*x') (hB.pow 2) (by rw [← mul_sub]; exact hx.mul_left _),
    res3_congr (f := ζ*y) (g := ζ*y') (hB.pow 2) (by rw [← mul_sub]; exact hy.mul_left _)]

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem crtTwist_char (hB : B.Monic) (ξ ζ : (Polynomial 𝕂)) (x y : Polynomial.degreeLT 𝕂 (B^2).natDegree) :
    (-(resChar (B^2) (B^2) (residue3 (hB.pow 2) ξ,residue3 (hB.pow 2) ζ))) (x,y) =
      crtTwist B ξ ζ x.val y.val := by
  have he (t u : (Polynomial 𝕂)) :
      res3 (B^2) ((residue3 (hB.pow 2) t).val * u) = res3 (B^2) (t*u) := by
    apply res3_congr (hB.pow 2)
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _
  rw [AddChar.neg_apply', crtTwist, AddChar.map_neg_eq_inv]
  simp only [resChar, he]
  rfl

theorem crtHat [Fintype (Polynomial.degreeLT 𝕂 (B^2).natDegree)] (hB : B.Monic)
    (f : (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (ξ ζ : (Polynomial 𝕂)) :
    varHat hB (fun x => f x.1.val x.2.val) ξ ζ =
      crtAverage B (fun x y => crtTwist B ξ ζ x y * f x y) := by
  have hc : Fintype.card (RP (B^2) (B^2)) = (Fintype.card 𝕂)^(4*B.natDegree) := by
    rw [pair_card, hB.natDegree_pow, show 2*B.natDegree + 2*B.natDegree = 4*B.natDegree by omega]
  rw [varHat, coeffHat, hc, Nat.cast_pow, Fintype.sum_prod_type, crtAverage,
    ← hB.natDegree_pow 2]
  simp_rw [basisBox_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_)
  rw [crtTwist_char hB]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {S : Finset (Polynomial 𝕂)} {J : (Polynomial 𝕂) → (Polynomial 𝕂)}

omit [CharP 𝕂 3] in
theorem crtAdd_product (S : Finset (Polynomial 𝕂)) (f : (Polynomial 𝕂) → 𝕂) :
    (standard 𝕂) (∑ P ∈ S, f P) = ∏ P ∈ S, (standard 𝕂) (f P) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P T hP ih => rw [sum_insert hP, prod_insert hP, AddChar.map_add_eq_mul, ih]

theorem crtTwist_prod (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hJ : ∀ P ∈ S, P^2 ∣ (crtCof S P)^2 * J P - 1) (ξ ζ x y : (Polynomial 𝕂)) :
    crtTwist (∏ P ∈ S, P) ξ ζ x y =
      ∏ P ∈ S, crtTwist P (J P*ξ) (J P*ζ) x y := by
  unfold crtTwist
  rw [crtResidue_of hS hJ, crtResidue_of hS hJ, ← sum_add_distrib,
    ← sum_neg_distrib, crtAdd_product]
  simp only [mul_assoc]

noncomputable def crtFactor (P j ξ ζ : (Polynomial 𝕂)) (f : (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) : ℂ :=
  crtAverage P (fun x y => crtTwist P (j*ξ) (j*ζ) x y * f x y)

theorem crtHat_prod (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hJ : ∀ P ∈ S, P^2 ∣ (crtCof S P)^2 * J P - 1)
    (hB : (∏ P ∈ S, P).Monic) [Fintype (Polynomial.degreeLT 𝕂 ((∏ P ∈ S, P)^2).natDegree)]
    (f : (Polynomial 𝕂) → (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ) (hf : ∀ P ∈ S, CrtPeriodic P (f P)) (ξ ζ : (Polynomial 𝕂)) :
    varHat hB (fun z => ∏ P ∈ S, f P z.1.val z.2.val) ξ ζ =
      ∏ P ∈ S, crtFactor P (J P) ξ ζ (f P) := by
  rw [crtHat hB (fun x y => ∏ P ∈ S, f P x y)]
  simp_rw [crtTwist_prod hS hJ, ← prod_mul_distrib]
  apply crtAverage_prod hS (fun P x y => crtTwist P (J P*ξ) (J P*ζ) x y * f P x y)
  intro P hp x y x' y' hx hy
  dsimp only
  rw [crtTwist_periodic (hS P hp).1 _ _ x y x' y' hx hy, hf P hp x y x' y' hx hy]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {P T J : (Polynomial 𝕂)}

theorem crtLinear (hP : P.Monic) (hi : Irreducible P) (hJ : P^2 ∣ T^2*J-1)
    (ξ ζ : (Polynomial 𝕂)) :
    ∃ l k α β : (Polynomial 𝕂), P ∣ ξ-T^2*derivative P*α ∧ P ∣ ζ-T^2*derivative P*β ∧
    ∀ x y : (Polynomial 𝕂), crtTwist P (J*ξ) (J*ζ) x y =
      jetResidueChar hP
        (-(AdjoinRoot.mk P l) * AdjoinRoot.mk P x + -(AdjoinRoot.mk P k) * AdjoinRoot.mk P y +
          -(AdjoinRoot.mk P α) * AdjoinRoot.mk P (derivative x) +
          -(AdjoinRoot.mk P β) * AdjoinRoot.mk P (derivative y)) := by
  obtain ⟨l,α,hξ,he⟩ := jetLocal_choice hP (crtSeparable hi) hJ ξ
  obtain ⟨k,β,hζ,hf⟩ := jetLocal_choice hP (crtSeparable hi) hJ ζ
  refine ⟨l,k,α,β,hξ,hζ,fun x y => ?_⟩
  rw [crtTwist, he, hf, ← res3_add, AddChar.map_neg_eq_inv, ← jetResidueChar_mk hP,
    ← AddChar.map_neg_eq_inv]
  simp only [map_add, map_mul, neg_mul]
  congr 1
  abel

abbrev CrtQuad (P : (Polynomial 𝕂)) := AdjoinRoot P → AdjoinRoot P → AdjoinRoot P → AdjoinRoot P → ℂ

noncomputable def crtEval (P : (Polynomial 𝕂)) (f : CrtQuad P) (x y : (Polynomial 𝕂)) : ℂ :=
  f (AdjoinRoot.mk P x) (AdjoinRoot.mk P y)
    (AdjoinRoot.mk P (derivative x)) (AdjoinRoot.mk P (derivative y))

theorem crtLinear_factor (hP : P.Monic) (hi : Irreducible P)
    [Fintype (AdjoinRoot P)] (hJ : P^2 ∣ T^2*J-1) (ξ ζ : (Polynomial 𝕂)) (f : CrtQuad P) :
    ∃ l k α β : (Polynomial 𝕂), P ∣ ξ-T^2*derivative P*α ∧ P ∣ ζ-T^2*derivative P*β ∧
      crtFactor P J ξ ζ (crtEval P f) =
        ((Fintype.card 𝕂 : ℂ)^(4*P.natDegree))⁻¹ * ∑ a, ∑ b, ∑ c, ∑ d,
          jetResidueChar hP (-(AdjoinRoot.mk P l)*a + -(AdjoinRoot.mk P k)*b +
            -(AdjoinRoot.mk P α)*c + -(AdjoinRoot.mk P β)*d) * f a b c d := by
  obtain ⟨l,k,α,β,hξ,hζ,ht⟩ := crtLinear hP hi hJ ξ ζ
  refine ⟨l,k,α,β,hξ,hζ,?_⟩
  unfold crtFactor crtEval
  simp_rw [ht]
  exact crtFour hP hi (fun a b c d =>
    jetResidueChar hP (-(AdjoinRoot.mk P l)*a + -(AdjoinRoot.mk P k)*b +
      -(AdjoinRoot.mk P α)*c + -(AdjoinRoot.mk P β)*d) * f a b c d)

end Chowla02

namespace Chowla02
open Finset
open scoped Classical ComplexConjugate

noncomputable def crtTerms (S : Finset (((Polynomial 𝕂) × (Polynomial 𝕂)) × (Polynomial 𝕂))) (T : (VarPair (𝕂 := 𝕂)) → Finset ((Polynomial 𝕂) × (Polynomial 𝕂))) :
    Finset (VarTerm (𝕂 := 𝕂)) :=
  (S ×ˢ S).biUnion fun p => {p} ×ˢ T p

variable {S : Finset (((Polynomial 𝕂) × (Polynomial 𝕂)) × (Polynomial 𝕂))} {T : (VarPair (𝕂 := 𝕂)) → Finset ((Polynomial 𝕂) × (Polynomial 𝕂))}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem crtTerms_mem {z : (VarTerm (𝕂 := 𝕂))} :
    z ∈ crtTerms S T ↔ z.1.1 ∈ S ∧ z.1.2 ∈ S ∧ z.2 ∈ T z.1 := by
  rw [crtTerms, mem_biUnion]
  constructor
  · rintro ⟨p,hp,hz⟩
    obtain ⟨he,ht⟩ := mem_product.mp hz
    have h := mem_singleton.mp he
    subst p
    exact ⟨(mem_product.mp hp).1, (mem_product.mp hp).2, ht⟩
  · rintro ⟨hi,hj,ht⟩
    exact ⟨z.1,mem_product.mpr ⟨hi,hj⟩,mem_product.mpr ⟨mem_singleton_self _,ht⟩⟩

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem crtTerms_sum_pair {E : Type*} [AddCommMonoid E]
    (S : Finset (((Polynomial 𝕂) × (Polynomial 𝕂)) × (Polynomial 𝕂))) (T : (VarPair (𝕂 := 𝕂)) → Finset ((Polynomial 𝕂) × (Polynomial 𝕂))) (F : (VarTerm (𝕂 := 𝕂)) → E) :
    ∑ z ∈ crtTerms S T, F z = ∑ p ∈ S ×ˢ S, ∑ ξ ∈ T p, F (p,ξ) := by
  have hd : Set.PairwiseDisjoint (↑(S ×ˢ S) : Set (VarPair (𝕂 := 𝕂)))
      (fun p => ({p} : Finset (VarPair (𝕂 := 𝕂))) ×ˢ T p) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun z hi hj => hij ?_
    exact (mem_singleton.mp (mem_product.mp hi).1).symm.trans
      (mem_singleton.mp (mem_product.mp hj).1)
  rw [crtTerms, sum_biUnion hd]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_product, sum_singleton]

theorem crtEnergy {α : Type*} (S : Finset (((Polynomial 𝕂) × (Polynomial 𝕂)) × (Polynomial 𝕂)))
    (T : (VarPair (𝕂 := 𝕂)) → Finset ((Polynomial 𝕂) × (Polynomial 𝕂))) (W : Finset α)
    (f : (((Polynomial 𝕂) × (Polynomial 𝕂)) × (Polynomial 𝕂)) → α → ℂ) (F : (VarTerm (𝕂 := 𝕂)) → ℂ)
    (hf : ∀ i ∈ S, ∀ j ∈ S, ∑ w ∈ W, f i w * conj (f j w) =
      (W.card : ℂ) * ∑ ξ ∈ T (i,j), F ((i,j),ξ)) :
    (∑ w ∈ W, ‖∑ i ∈ S, f i w‖^2) = (W.card : ℝ) * ‖∑ z ∈ crtTerms S T, F z‖ := by
  have he (w : α) : ((‖∑ i ∈ S, f i w‖^2 : ℝ) : ℂ) =
      ∑ p ∈ S ×ˢ S, f p.1 w * conj (f p.2 w) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul, sum_product]
    simp only [mul_sum]
  have hs : ((∑ w ∈ W, ‖∑ i ∈ S, f i w‖^2 : ℝ) : ℂ) =
      (W.card : ℂ) * ∑ z ∈ crtTerms S T, F z := by
    simp only [Complex.ofReal_sum, he]
    rw [sum_comm, crtTerms_sum_pair, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    exact hf p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
  have hn : 0 ≤ ∑ w ∈ W, ‖∑ i ∈ S, f i w‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h := congrArg norm hs
  rwa [Complex.norm_real, Real.norm_of_nonneg hn, norm_mul, Complex.norm_natCast] at h

end Chowla02

namespace Chowla02
open Finset
open scoped ComplexConjugate

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

noncomputable def crtRow (ψ : AddChar K ℂ) (z u v a b c d : K) : ℂ :=
  if a*d - c*b ≠ 0 ∧ u*a + v*b = 0 then
    ψ (z*(u*c + v*d)/(a*d - c*b)^2)
  else 0

theorem crtRow_conj (ψ : AddChar K ℂ) (z u v a b c d : K) :
    conj (crtRow ψ z u v a b c d) = crtRow ψ (-z) u v a b c d := by
  unfold crtRow
  split
  · rw [neg_mul, neg_div, ψ.map_neg_eq_inv, ψ.inv_apply_eq_conj]
  · rw [map_zero]

theorem crtRow_single (ψ : AddChar K ℂ) (z u v l k α β : K) :
    (∑ a, ∑ b, ∑ c, ∑ d, ψ (l*a + k*b + α*c + β*d) * crtRow ψ z u v a b c d) =
      slopeMode ψ z u v l k α β := by
  unfold slopeMode
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  unfold crtRow
  split
  · rw [← ψ.map_add_eq_mul]
    congr 1
    ring
  · rw [mul_zero]

theorem crtRow_shared (ψ : AddChar K ℂ) (z z' u v u' v' l k α β : K) :
    (∑ a, ∑ b, ∑ c, ∑ d, ψ (l*a + k*b + α*c + β*d) *
      (crtRow ψ z u v a b c d * conj (crtRow ψ z' u' v' a b c d))) =
      sharedMode ψ z z' u v u' v' l k α β := by
  unfold sharedMode
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [crtRow_conj]
  unfold crtRow
  by_cases h₁ : a*d - c*b ≠ 0 ∧ u*a + v*b = 0
  · rw [ite_eq_left h₁]
    by_cases h₂ : a*d - c*b ≠ 0 ∧ u'*a + v'*b = 0
    · have h : a*d - c*b ≠ 0 ∧ u*a + v*b = 0 ∧ u'*a + v'*b = 0 := ⟨h₁.1,h₁.2,h₂.2⟩
      rw [ite_eq_left h₂, ite_eq_left h, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
      congr 1
      ring
    · have h : ¬ (a*d - c*b ≠ 0 ∧ u*a + v*b = 0 ∧ u'*a + v'*b = 0) :=
        fun hh => h₂ ⟨hh.1,hh.2.2⟩
      rw [ite_eq_right h₂, ite_eq_right h, mul_zero, mul_zero]
  · have h : ¬ (a*d - c*b ≠ 0 ∧ u*a + v*b = 0 ∧ u'*a + v'*b = 0) :=
      fun hh => h₁ ⟨hh.1,hh.2.1⟩
    rw [ite_eq_right h₁, ite_eq_right h, zero_mul, mul_zero]

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped ComplexConjugate Classical

variable {P T J ξ ζ α β : (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem crtDerivative (hξ : P ∣ ξ-T^2*derivative P*α)
    (hζ : P ∣ ζ-T^2*derivative P*β) (t : (Polynomial 𝕂) × (Polynomial 𝕂))
    (h : (AdjoinRoot.mk P t.2)^3 * (-AdjoinRoot.mk P α) -
      (AdjoinRoot.mk P t.1)^3 * (-AdjoinRoot.mk P β) = 0) :
    P ∣ freqCross ξ ζ t := by
  apply jetLocal_dvd hξ hζ
  apply AdjoinRoot.mk_eq_zero.mp
  rw [map_sub, map_mul, map_mul, map_pow, map_pow]
  rw [mul_neg, mul_neg, sub_eq_zero, neg_inj] at h
  exact sub_eq_zero.mpr h

variable [Fact (Irreducible P)]

noncomputable def crtLine (hP : P.Monic) (z : AdjoinRoot P) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) : CrtQuad P :=
  crtRow (jetResidueChar hP) z ((AdjoinRoot.mk P t.1)^3) ((AdjoinRoot.mk P t.2)^3)

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem crtLine_conj (hP : P.Monic) (z : AdjoinRoot P) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) (x y : (Polynomial 𝕂)) :
    conj (crtEval P (crtLine hP z t) x y) = crtEval P (crtLine hP (-z) t) x y := by
  let _ := crtField hP
  exact crtRow_conj _ _ _ _ _ _ _ _

theorem crtFactor_single (hP : P.Monic) (hJ : P^2 ∣ T^2*J-1) (ξ ζ : (Polynomial 𝕂))
    {z : AdjoinRoot P} (hz : z ≠ 0) {t : (Polynomial 𝕂) × (Polynomial 𝕂)} (ht : ¬P ∣ t.1 ∨ ¬P ∣ t.2) :
    let W := crtFactor P J ξ ζ (crtEval P (crtLine hP z t))
    (W ≠ 0 → P ∣ freqCross ξ ζ t) ∧ ‖W‖ * (Fintype.card 𝕂 : ℝ)^(2*P.natDegree) ≤ 4 := by
  let _ := crtField hP
  have hi : Irreducible P := Fact.out
  have : CharP (AdjoinRoot P) 3 :=
    charP_of_injective_algebraMap (algebraMap 𝕂 (AdjoinRoot P)).injective 3
  have hp := jetResidueChar_ne_one hP hi.natDegree_pos
  obtain ⟨l,k,α,β,hξ,hζ,h⟩ := crtLinear_factor hP hi hJ ξ ζ (crtLine hP z t)
  unfold crtLine at h
  rw [crtRow_single] at h
  dsimp only
  rw [show crtFactor P J ξ ζ (crtEval P (crtLine hP z t)) = _ from h]
  constructor
  · intro hn
    exact crtDerivative hξ hζ t
      (slopeMode_support _ hp _ _ _ _ _ _ _ (right_ne_zero_of_mul hn))
  · apply crtFour_norm hP
    apply slopeMode_bound _ hp _ _ _ _ _ _ _ hz
    exact ht.imp (fun hx => pow_ne_zero 3 (fun he => hx (AdjoinRoot.mk_eq_zero.mp he)))
      (fun hx => pow_ne_zero 3 (fun he => hx (AdjoinRoot.mk_eq_zero.mp he)))

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical ComplexConjugate

variable {P T J A A' : (Polynomial 𝕂)} [Fact (Irreducible P)]

theorem crtFactor_shared (hP : P.Monic) (hJ : P^2 ∣ T^2*J-1) (ξ ζ : (Polynomial 𝕂))
    {z : AdjoinRoot P} (hz : z ≠ 0) (ha : AdjoinRoot.mk P A ≠ 0) (ha' : AdjoinRoot.mk P A' ≠ 0)
    {t : (Polynomial 𝕂) × (Polynomial 𝕂)} (ht : ¬P ∣ t.1 ∨ ¬P ∣ t.2) (t' : (Polynomial 𝕂) × (Polynomial 𝕂)) :
    let W := crtFactor P J ξ ζ (fun x y =>
      crtEval P (crtLine hP (z/(AdjoinRoot.mk P A)^3) t) x y *
      conj (crtEval P (crtLine hP (z/(AdjoinRoot.mk P A')^3) t') x y))
    (W ≠ 0 → P ∣ cancelDet t t' ∧ P ∣ freqCross ξ ζ t ∧ P ∣ freqCross ξ ζ t') ∧
      ‖W‖ * (Fintype.card 𝕂 : ℝ)^(2*P.natDegree) ≤
        4 * (if P ∣ A*t'.1-A'*t.1 ∧ P ∣ A*t'.2-A'*t.2 then (Fintype.card 𝕂 : ℝ)^P.natDegree else 1) := by
  let _ := crtField hP
  have hi : Irreducible P := Fact.out
  have : CharP (AdjoinRoot P) 3 :=
    charP_of_injective_algebraMap (algebraMap 𝕂 (AdjoinRoot P)).injective 3
  let φ := AdjoinRoot.mk P
  let ψ := jetResidueChar hP
  have hp : ψ ≠ 1 := jetResidueChar_ne_one hP hi.natDegree_pos
  have hφ (u : (Polynomial 𝕂)) : φ u = 0 ↔ P ∣ u := AdjoinRoot.mk_eq_zero
  let f : CrtQuad P := fun a b c d =>
    crtLine hP (z/(φ A)^3) t a b c d * conj (crtLine hP (z/(φ A')^3) t' a b c d)
  change (crtFactor P J ξ ζ (crtEval P f) ≠ 0 → _) ∧
    ‖crtFactor P J ξ ζ (crtEval P f)‖ * _ ≤ _
  obtain ⟨l,k,α,β,hξ,hζ,h⟩ := crtLinear_factor hP hi hJ ξ ζ f
  have h' := h
  unfold f crtLine at h'
  rw [crtRow_shared] at h'
  rw [show crtFactor P J ξ ζ (crtEval P f) = _ from h']
  constructor
  · intro hn
    have hh := right_ne_zero_of_mul hn
    have hdet := sharedSupport_det ψ φ hφ t t' _ _ _ _ _ _ hh
    have hne := div_ne_zero hz (pow_ne_zero 3 ha')
    obtain ⟨h₁,h₂⟩ := sharedMode_support ψ hp _ _ _ _ _ _ _ _ _ _ hne hh
    exact ⟨hdet,crtDerivative hξ hζ t h₁,crtDerivative hξ hζ t' h₂⟩
  · apply crtFour_norm hP
    have ht' : φ t.1 ≠ 0 ∨ φ t.2 ≠ 0 :=
      ht.imp (fun ha he => ha ((hφ _).mp he)) (fun ha he => ha ((hφ _).mp he))
    refine (sharedSupport_bound ψ hp φ hφ z hz ha ha' t t' ht' _ _ _ _).trans ?_
    split
    · rw [crtField_card hP, Nat.cast_pow, pow_succ _ 2]
      have hn : (0:ℝ) ≤ (Fintype.card 𝕂 : ℝ)^P.natDegree := by positivity
      nlinarith [show 0 ≤ ((Fintype.card 𝕂 : ℝ)^P.natDegree)^2 * (Fintype.card 𝕂)^P.natDegree by positivity]
    · rw [mul_one]

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical ComplexConjugate

abbrev CrtBase := (P : (Polynomial 𝕂)) → AdjoinRoot P

noncomputable def crtPart (Z : (CrtBase (𝕂 := 𝕂))) (I : Finset (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) (P : (Polynomial 𝕂)) :
    (Polynomial 𝕂) → (Polynomial 𝕂) → ℂ :=
  if h : P.Monic ∧ Irreducible P then
    let _ : Fact (Irreducible P) := ⟨h.2⟩
    crtEval P (crtLine h.1 (Z P / (AdjoinRoot.mk P (crtCof I P))^3) t)
  else fun _ _ => 0

noncomputable def crtPair (Z : (CrtBase (𝕂 := 𝕂))) (I J : Finset (Polynomial 𝕂)) (t t' : (Polynomial 𝕂) × (Polynomial 𝕂))
    (P x y : (Polynomial 𝕂)) : ℂ :=
  (if P ∈ I then crtPart Z I t P x y else 1) *
    (if P ∈ J then conj (crtPart Z J t' P x y) else 1)

noncomputable def crtValue (Z : (CrtBase (𝕂 := 𝕂))) (I : Finset (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) (x y : (Polynomial 𝕂)) : ℂ :=
  ∏ P ∈ I, crtPart Z I t P x y

variable {I J : Finset (Polynomial 𝕂)} {P j T : (Polynomial 𝕂)}

omit [CharP 𝕂 3] in
theorem crtPair_prod (Z : (CrtBase (𝕂 := 𝕂))) (I J : Finset (Polynomial 𝕂)) (t t' : (Polynomial 𝕂) × (Polynomial 𝕂)) (x y : (Polynomial 𝕂)) :
    (∏ P ∈ I ∪ J, crtPair Z I J t t' P x y) =
      crtValue Z I t x y * conj (crtValue Z J t' x y) := by
  unfold crtValue crtPair
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, inter_eq_right.mpr subset_union_left,
    inter_eq_right.mpr subset_union_right, map_prod]

theorem crtPart_periodic (h : P.Monic ∧ Irreducible P) (Z : (CrtBase (𝕂 := 𝕂)))
    (I : Finset (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) : CrtPeriodic P (crtPart Z I t P) := by
  unfold crtPart
  rw [dite_eq_left h]
  exact crtFour_periodic h.2 _

theorem crtPair_periodic (h : P.Monic ∧ Irreducible P) (Z : (CrtBase (𝕂 := 𝕂)))
    (I J : Finset (Polynomial 𝕂)) (t t' : (Polynomial 𝕂) × (Polynomial 𝕂)) : CrtPeriodic P (crtPair Z I J t t' P) := by
  intro x y x' y' hx hy
  rw [crtPair, crtPair, crtPart_periodic h Z I t x y x' y' hx hy,
    crtPart_periodic h Z J t' x y x' y' hx hy]

theorem crtCof_nonzero (hI : ∀ Q ∈ I, Q.Monic ∧ Irreducible Q) (hP : P ∈ I) :
    AdjoinRoot.mk P (crtCof I P) ≠ 0 := by
  intro h
  have hd := AdjoinRoot.mk_eq_zero.mp h
  exact (hI P hP).2.not_isUnit ((crtCof_coprime hI hP).isUnit_of_dvd hd)

theorem crtPart_shared {Z : (CrtBase (𝕂 := 𝕂))} (hS : ∀ Q ∈ I ∪ J, Q.Monic ∧ Irreducible Q)
    (hP : P ∈ I ∩ J) (hz : Z P ≠ 0)
    (hJ : P^2 ∣ T^2*j-1) (ξ ζ : (Polynomial 𝕂))
    {t : (Polynomial 𝕂) × (Polynomial 𝕂)} (ht : ¬P ∣ t.1 ∨ ¬P ∣ t.2) (t' : (Polynomial 𝕂) × (Polynomial 𝕂)) :
    let W := crtFactor P j ξ ζ (crtPair Z I J t t' P)
    (W ≠ 0 → P ∣ cancelDet t t' ∧ P ∣ freqCross ξ ζ t ∧ P ∣ freqCross ξ ζ t') ∧
      ‖W‖ * (Fintype.card 𝕂 : ℝ)^(2*P.natDegree) ≤
        4 * (if P ∈ varSharedPrimes I J t t' then (Fintype.card 𝕂 : ℝ)^P.natDegree else 1) := by
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hP
  have h := hS P (mem_union_left _ h₁)
  let _ : Fact (Irreducible P) := ⟨h.2⟩
  have hC := crtCof_nonzero (fun Q hQ => hS Q (mem_union_left _ (mem_inter.mp hQ).1)) hP
  have hA := crtCof_nonzero (fun Q hQ => hS Q (mem_union_left _ hQ)) h₁
  have hA' := crtCof_nonzero (fun Q hQ => hS Q (mem_union_right _ hQ)) h₂
  rw [crtCof_inter hP, map_mul] at hA
  rw [crtCof_inter_right hP, map_mul] at hA'
  have hW := crtFactor_shared h.1 hJ ξ ζ (div_ne_zero hz (pow_ne_zero 3 hC))
    (right_ne_zero_of_mul hA) (right_ne_zero_of_mul hA') ht t'
  have he : crtPair Z I J t t' P = (fun x y =>
      crtEval P (crtLine h.1 (Z P / (AdjoinRoot.mk P (crtCof (I ∩ J) P))^3 /
        (AdjoinRoot.mk P (∏ Q ∈ I \ J,Q))^3) t) x y *
      conj (crtEval P (crtLine h.1 (Z P / (AdjoinRoot.mk P (crtCof (I ∩ J) P))^3 /
        (AdjoinRoot.mk P (∏ Q ∈ J \ I,Q))^3) t') x y)) := by
    funext x y
    rw [crtPair, ite_eq_left h₁, ite_eq_left h₂]
    unfold crtPart
    rw [dite_eq_left h, dite_eq_left h]
    rw [crtCof_inter hP, crtCof_inter_right hP, map_mul, map_mul, mul_pow, mul_pow, div_div,
      div_div]
  rw [he]
  simp only [varSharedPrimes, mem_filter, hP, true_and]
  exact hW

theorem crtPair_bound {Z : (CrtBase (𝕂 := 𝕂))} (hS : ∀ Q ∈ I ∪ J, Q.Monic ∧ Irreducible Q)
    (hP : P ∈ I ∪ J) (hz : Z P ≠ 0)
    (hJ : P^2 ∣ T^2*j-1) (ξ ζ : (Polynomial 𝕂))
    {t t' : (Polynomial 𝕂) × (Polynomial 𝕂)} (ht : P ∈ I → ¬P ∣ t.1 ∨ ¬P ∣ t.2)
    (ht' : P ∈ J → ¬P ∣ t'.1 ∨ ¬P ∣ t'.2) :
    let W := crtFactor P j ξ ζ (crtPair Z I J t t' P)
    (P ∈ I ∩ J → W ≠ 0 → P ∣ cancelDet t t') ∧
    (P ∈ I → W ≠ 0 → P ∣ freqCross ξ ζ t) ∧
    (P ∈ J → W ≠ 0 → P ∣ freqCross ξ ζ t') ∧
      ‖W‖ * (Fintype.card 𝕂 : ℝ)^(2*P.natDegree) ≤
        4 * (if P ∈ varSharedPrimes I J t t' then (Fintype.card 𝕂 : ℝ)^P.natDegree else 1) := by
  have h := hS P hP
  let _ : Fact (Irreducible P) := ⟨h.2⟩
  by_cases hs : P ∈ I ∩ J
  · obtain ⟨hd,hn⟩ := crtPart_shared hS hs hz hJ ξ ζ (ht (mem_inter.mp hs).1) t'
    exact ⟨fun _ hw => (hd hw).1,fun _ hw => (hd hw).2.1,fun _ hw => (hd hw).2.2,hn⟩
  have he : P ∉ varSharedPrimes I J t t' := fun hp => hs (mem_filter.mp hp).1
  rcases mem_union.mp hP with h₁ | h₂
  · have h₂ : P ∉ J := fun h' => hs (mem_inter.mpr ⟨h₁,h'⟩)
    have ha := crtCof_nonzero (fun Q hQ => hS Q (mem_union_left _ hQ)) h₁
    have hx := crtFactor_single h.1 hJ ξ ζ (div_ne_zero hz (pow_ne_zero 3 ha)) (ht h₁)
    have eq : crtPair Z I J t t' P =
        crtEval P (crtLine h.1 (Z P/(AdjoinRoot.mk P (crtCof I P))^3) t) := by
      funext x y
      rw [crtPair, ite_eq_left h₁, ite_eq_right h₂, mul_one, crtPart, dite_eq_left h]
    rw [eq]
    simp only [hs, he, h₁, h₂, ite_false, mul_one]
    exact ⟨fun h' => False.elim h',fun _ => hx.1,fun h' => False.elim h',hx.2⟩
  · have h₁ : P ∉ I := fun h' => hs (mem_inter.mpr ⟨h',h₂⟩)
    have ha := crtCof_nonzero (fun Q hQ => hS Q (mem_union_right _ hQ)) h₂
    have hx := crtFactor_single h.1 hJ ξ ζ (neg_ne_zero.mpr (div_ne_zero hz (pow_ne_zero 3 ha))) (ht' h₂)
    have eq : crtPair Z I J t t' P =
        crtEval P (crtLine h.1 (-(Z P/(AdjoinRoot.mk P (crtCof J P))^3)) t') := by
      funext x y
      rw [crtPair, ite_eq_right h₁, ite_eq_left h₂, one_mul, crtPart, dite_eq_left h]
      exact crtLine_conj _ _ _ _ _
    rw [eq]
    simp only [hs, he, h₁, h₂, ite_false, mul_one]
    exact ⟨fun h' => False.elim h',fun h' => False.elim h',fun _ => hx.1,hx.2⟩

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical ComplexConjugate

abbrev CrtIndex := ((Polynomial 𝕂) × (Polynomial 𝕂)) × (Polynomial 𝕂)

structure CrtValid (r v x y : ℕ) (Z : (CrtBase (𝕂 := 𝕂))) (R : (Polynomial 𝕂))
    (i : (CrtIndex (𝕂 := 𝕂))) (I : Finset (Polynomial 𝕂)) : Prop where
  ht : i.1 ∈ basisBox (𝕂 := 𝕂) x ×ˢ basisBox (𝕂 := 𝕂) y
  hY : i.2 = ∏ P ∈ I, P
  hv : (∏ P ∈ I, P).natDegree = v
  hp : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree
  hc : ∀ P ∈ I, IsCoprime P R
  hz : ∀ P ∈ I, Z P ≠ 0
  hn : ∀ P ∈ I, ¬ P ∣ i.1.1 ∨ ¬ P ∣ i.1.2

variable {r v x y : ℕ} {Z : (CrtBase (𝕂 := 𝕂))} {R : (Polynomial 𝕂)} {i j : (CrtIndex (𝕂 := 𝕂))} {I J : Finset (Polynomial 𝕂)}

omit [CharP 𝕂 3] in
theorem CrtValid.primes (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J) :
    ∀ P ∈ I ∪ J, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree :=
  fun P h => (mem_union.mp h).elim (hi.hp P) (hj.hp P)

theorem CrtValid.good (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J) :
    ∀ P ∈ I ∪ J, P.Monic ∧ Irreducible P :=
  fun P h => ⟨(hi.primes hj P h).1,(hi.primes hj P h).2.1⟩

theorem CrtValid.monic (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J) :
    (∏ P ∈ I ∪ J, P).Monic :=
  monic_prod_of_monic _ _ fun P hp => (hi.good hj P hp).1

omit [CharP 𝕂 3] in
theorem CrtValid.coprime (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J) :
    IsCoprime (∏ P ∈ I ∪ J, P) R :=
  IsCoprime.prod_left fun P hp => (mem_union.mp hp).elim (hi.hc P) (hj.hc P)

theorem crtIndex_local (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J)
    [Fintype (Polynomial.degreeLT 𝕂 ((∏ P ∈ I ∪ J, P)^2).natDegree)]
    {L D : ℕ} {s : (Polynomial 𝕂) × (Polynomial 𝕂)} (hs : s ∈ basisBox (𝕂 := 𝕂) L ×ˢ basisBox (𝕂 := 𝕂) D)
    {ξ ζ : (Polynomial 𝕂)} (he : s = (jetUnit (∏ P ∈ I ∪ J, P) R ξ, jetUnit (∏ P ∈ I ∪ J, P) R ζ))
    {C : ℂ} (hC : ‖C‖ ≤ ‖varHat (hi.monic hj)
      (fun z => ∏ P ∈ I ∪ J, crtPair Z I J i.1 j.1 P z.1.val z.2.val) ξ ζ‖) :
    ∃ F : (Polynomial 𝕂) → ℂ, VarLocal r v x y (∏ P ∈ I ∩ J, P).natDegree
      (varSharedM I J i.1 j.1).natDegree L D ((i,j),s) C I J R ξ ζ F := by
  obtain ⟨a,ha,_⟩ := crtResidue (hi.good hj) 2
  let F (P : (Polynomial 𝕂)) := crtFactor P (a P) ξ ζ (crtPair Z I J i.1 j.1 P)
  have h (P : (Polynomial 𝕂)) (hp : P ∈ I ∪ J) := crtPair_bound (hi.good hj) hp
    (show Z P ≠ 0 from (mem_union.mp hp).elim (hi.hz P) (hj.hz P)) (ha P hp) ξ ζ (hi.hn P) (hj.hn P)
  rw [crtHat_prod (hi.good hj) ha (hi.monic hj) (crtPair Z I J i.1 j.1)
    (fun P hp => crtPair_periodic (hi.good hj P hp) _ _ _ _ _)] at hC
  exact ⟨F, hi.ht, hj.ht, hs, hi.hY, hj.hY, hi.hv, hj.hv, rfl, rfl, hi.primes hj,
    hi.coprime hj, he, fun P hp => (h P (mem_union_left _ (mem_inter.mp hp).1)).1 hp,
    fun P hp => (h P (mem_union_left _ hp)).2.1 hp,
    fun P hp => (h P (mem_union_right _ hp)).2.2.1 hp, hC, fun P hp => (h P hp).2.2.2⟩

end Chowla02

namespace Chowla02
open Polynomial Finset
open scoped Classical ComplexConjugate

variable {r v x y : ℕ} {Z : (CrtBase (𝕂 := 𝕂))} {R : (Polynomial 𝕂)} {i j : (CrtIndex (𝕂 := 𝕂))} {I J : Finset (Polynomial 𝕂)}

theorem crtValue_residue (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J)
    (X Y : (Polynomial 𝕂)) :
    (∏ P ∈ I ∪ J, crtPair Z I J i.1 j.1 P
      (residue3 ((hi.monic hj).pow 2) X).val (residue3 ((hi.monic hj).pow 2) Y).val) =
        crtValue Z I i.1 X Y * conj (crtValue Z J j.1 X Y) := by
  rw [← crtPair_prod]
  exact CrtPeriodic.prod (crtPair Z I J i.1 j.1)
    (fun P hP => crtPair_periodic (hi.good hj P hP) _ _ _ _ _) _ _ _ _
    (dvd_modByMonic_sub _ _) (dvd_modByMonic_sub _ _)

theorem crtIndex_expand (hi : CrtValid r v x y Z R i I) (hj : CrtValid r v x y Z R j J)
    (A C : (Polynomial 𝕂)) (m n : ℕ) [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 n)]
    {p q : ℂ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    let d := (∏ P ∈ I ∪ J, P).natDegree
    let T := basisBox (𝕂 := 𝕂) (2*d-m) ×ˢ basisBox (𝕂 := 𝕂) (2*d-n)
    ∃ F : (Polynomial 𝕂) × (Polynomial 𝕂) → ℂ,
      (∑ a : Polynomial.degreeLT 𝕂 m, ∑ b : Polynomial.degreeLT 𝕂 n,
        (p * crtValue Z I i.1 (A+R*a.val) (C+R*b.val)) *
        conj (q * crtValue Z J j.1 (A+R*a.val) (C+R*b.val))) =
        (Fintype.card 𝕂 : ℂ)^(m+n) * ∑ s ∈ T, F s ∧
      ∀ s ∈ T, ∃ ξ ζ f, VarLocal r v x y (∏ P ∈ I ∩ J, P).natDegree
        (varSharedM I J i.1 j.1).natDegree (2*d-m) (2*d-n)
        ((i,j),s) (F s) I J R ξ ζ f := by
  let B := ∏ P ∈ I ∪ J, P
  let _ := boxFintype (𝕂 := 𝕂) (B^2).natDegree
  let f : RP (B^2) (B^2) → ℂ := fun z => ∏ P ∈ I ∪ J, crtPair Z I J i.1 j.1 P z.1.val z.2.val
  obtain ⟨U,hU,_,hinv⟩ := varReindex (hi.monic hj) (hi.coprime hj)
  let K (s : (Polynomial 𝕂) × (Polynomial 𝕂)) := varTranslate (hi.monic hj) f A C (jetUnit B U s.1) (jetUnit B U s.2)
  refine ⟨fun s => p*conj q*K s,?_,?_⟩
  · rw [← mul_sum, mul_left_comm, sum_product]
    have he := varPoisson (hi.monic hj) (hi.coprime hj) hU A C m n f
    refine Eq.trans ?_ (congrArg (p*conj q*·) he)
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    dsimp only [f]
    rw [crtValue_residue hi hj, map_mul]
    ring
  · intro s hs
    obtain ⟨hs₁,hs₂⟩ := mem_product.mp hs
    have hi' {s : (Polynomial 𝕂)} {m : ℕ} (hs : s ∈ basisBox (𝕂 := 𝕂) (2*B.natDegree-m)) :
        jetUnit B R (jetUnit B U s) = s :=
      hinv s ((basisBox_mem _ _).mpr
        (((basisBox_mem _ _).mp hs).trans_le (Nat.cast_le.mpr (Nat.sub_le _ _))))
    refine ⟨jetUnit B U s.1,jetUnit B U s.2,crtIndex_local hi hj hs
      (Prod.ext (hi' hs₁).symm (hi' hs₂).symm) ?_⟩
    have hc : ‖p*conj q‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_mul hp hq (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hc).trans_eq ?_
    exact varTranslate_norm (hi.monic hj) f A C _ _

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical ComplexConjugate

variable {r v x y : ℕ} {Z : (CrtBase (𝕂 := 𝕂))} {R : (Polynomial 𝕂)}

noncomputable def crtSeries (Z : (CrtBase (𝕂 := 𝕂))) (S : Finset (CrtIndex (𝕂 := 𝕂)))
    (I : (CrtIndex (𝕂 := 𝕂)) → Finset (Polynomial 𝕂)) (p : (CrtIndex (𝕂 := 𝕂)) → ℂ) (E K : (Polynomial 𝕂)) : ℂ :=
  ∑ i ∈ S, p i * crtValue Z (I i) i.1 E K

theorem crtFamily (A C : (Polynomial 𝕂)) (m n : ℕ) [Fintype (Polynomial.degreeLT 𝕂 m)] [Fintype (Polynomial.degreeLT 𝕂 n)]
    (S : Finset (CrtIndex (𝕂 := 𝕂))) (I : (CrtIndex (𝕂 := 𝕂)) → Finset (Polynomial 𝕂)) (p : (CrtIndex (𝕂 := 𝕂)) → ℂ)
    (hS : ∀ i ∈ S, CrtValid r v x y Z R i (I i)) (hp : ∀ i ∈ S, ‖p i‖ ≤ 1) :
    ∃ (T : Finset (VarTerm (𝕂 := 𝕂))) (F : (VarTerm (𝕂 := 𝕂)) → ℂ),
      (∑ a : Polynomial.degreeLT 𝕂 m, ∑ b : Polynomial.degreeLT 𝕂 n,
        ‖crtSeries Z S I p (A+R*a.val) (C+R*b.val)‖^2) =
        (Fintype.card 𝕂 : ℝ)^(m+n) * ‖∑ z ∈ T, F z‖ ∧
      ∀ z ∈ T, ∃ g h I' J' ξ ζ f, VarLocal r v x y g h
        (2*(2*v-g)-m) (2*(2*v-g)-n) z (F z) I' J' R ξ ζ f := by
  let d (u : (VarPair (𝕂 := 𝕂))) := (∏ P ∈ I u.1 ∪ I u.2, P).natDegree
  let T (u : (VarPair (𝕂 := 𝕂))) := basisBox (𝕂 := 𝕂) (2*d u-m) ×ˢ basisBox (𝕂 := 𝕂) (2*d u-n)
  let a (i : (CrtIndex (𝕂 := 𝕂))) (z : Polynomial.degreeLT 𝕂 m × Polynomial.degreeLT 𝕂 n) :=
    p i * crtValue Z (I i) i.1 (A+R*z.1.val) (C+R*z.2.val)
  let W := (univ : Finset (Polynomial.degreeLT 𝕂 m × Polynomial.degreeLT 𝕂 n))
  have hc : W.card = (Fintype.card 𝕂)^(m+n) := by
    rw [show W = univ by rfl, card_univ, Fintype.card_prod, degreeLT_card_three,
      degreeLT_card_three, pow_add]
  have hex (u : (VarPair (𝕂 := 𝕂))) : ∃ F : (Polynomial 𝕂) × (Polynomial 𝕂) → ℂ, u.1 ∈ S → u.2 ∈ S →
      (∑ w ∈ W, a u.1 w * conj (a u.2 w)) = (W.card:ℂ) * ∑ s ∈ T u, F s ∧
      ∀ s ∈ T u, ∃ g h I' J' ξ ζ f, VarLocal r v x y g h
        (2*(2*v-g)-m) (2*(2*v-g)-n) (u,s) (F s) I' J' R ξ ζ f := by
    by_cases hu : u.1 ∈ S ∧ u.2 ∈ S
    · have h₁ := hS _ hu.1
      have h₂ := hS _ hu.2
      obtain ⟨F,he,hl⟩ := crtIndex_expand h₁ h₂ A C m n (hp _ hu.1) (hp _ hu.2)
      refine ⟨F,fun _ _ => ⟨?_,?_⟩⟩
      · rw [hc, Nat.cast_pow, show W = univ by rfl, Fintype.sum_prod_type]
        exact he
      intro s hs
      obtain ⟨ξ,ζ,f,hf⟩ := hl s hs
      rw [varShared_union_degree (h₁.primes h₂) h₁.hv h₂.hv] at hf
      exact ⟨_,_,_,_,ξ,ζ,f,hf⟩
    exact ⟨fun _ => 0,fun h₁ h₂ => (hu ⟨h₁,h₂⟩).elim⟩
  let F (z : (VarTerm (𝕂 := 𝕂))) := Classical.choose (hex z.1) z.2
  refine ⟨crtTerms S T,F,?_,?_⟩
  · have he := crtEnergy S T W a F (fun i hi j hj =>
      (Classical.choose_spec (hex (i,j)) hi hj).1)
    rw [hc, Nat.cast_pow, show W = univ by rfl, Fintype.sum_prod_type] at he
    exact he
  intro z hz
  obtain ⟨h₁,h₂,hs⟩ := crtTerms_mem.mp hz
  exact (Classical.choose_spec (hex z.1) h₁ h₂).2 z.2 hs

end Chowla02

namespace Chowla02
open Finset Polynomial Window
open scoped Classical

variable {n d e r k l w q u δ : ℕ} {R : (Polynomial 𝕂)}

def CrtSeriesOn (r v x y l w δ : ℕ) (R A C : (Polynomial 𝕂)) (G : (Polynomial 𝕂) × (Polynomial 𝕂) → ℂ) : Prop :=
  ∃ (Z : (CrtBase (𝕂 := 𝕂))) (S : Finset (CrtIndex (𝕂 := 𝕂))) (I : (CrtIndex (𝕂 := 𝕂)) → Finset (Polynomial 𝕂)) (p : (CrtIndex (𝕂 := 𝕂)) → ℂ),
    (∀ i ∈ S, CrtValid r v x y Z R i (I i)) ∧ (∀ i ∈ S, ‖p i‖ ≤ 1) ∧
    ∀ E ∈ boundFiber R (l+1) δ A, ∀ K ∈ boundFiber R (w+1) δ C,
      G (E,K) = crtSeries Z S I p E K

theorem crtSeriesOn_expand {v x y : ℕ} {G : (Polynomial 𝕂) × (Polynomial 𝕂) → ℂ}
    (hR : R ≠ 0) {A C : (Polynomial 𝕂)} (h : CrtSeriesOn r v x y l w δ R A C G) :
    let m := l+1-δ-R.natDegree
    let n' := w+1-δ-R.natDegree
    ∃ (T : Finset (VarTerm (𝕂 := 𝕂))) (F : (VarTerm (𝕂 := 𝕂)) → ℂ),
      (∑ E ∈ boundFiber R (l+1) δ A, ∑ K ∈ boundFiber R (w+1) δ C, ‖G (E,K)‖^2) =
        (Fintype.card 𝕂 : ℝ)^(m+n') * ‖∑ z ∈ T, F z‖ ∧
      ∀ z ∈ T, ∃ g h I J ξ ζ f, VarLocal r v x y g h
        (2*(2*v-g)-m) (2*(2*v-g)-n') z (F z) I J R ξ ζ f := by
  obtain ⟨Z,S,I,p,hS,hp,hf⟩ := h
  let _ := boxFintype (𝕂 := 𝕂) (l+1-δ-R.natDegree)
  let _ := boxFintype (𝕂 := 𝕂) (w+1-δ-R.natDegree)
  obtain ⟨T,F,he,hl⟩ := crtFamily A C (l+1-δ-R.natDegree) (w+1-δ-R.natDegree) S I p hS hp
  refine ⟨T,F,?_,hl⟩
  rw [← he]
  have he' : (∑ E ∈ boundFiber R (l+1) δ A, ∑ K ∈ boundFiber R (w+1) δ C, ‖G (E,K)‖^2) =
      ∑ E ∈ boundFiber R (l+1) δ A, ∑ K ∈ boundFiber R (w+1) δ C,
        ‖crtSeries Z S I p E K‖^2 :=
    sum_congr rfl fun E hE => sum_congr rfl fun K hK => by rw [hf E hE K hK]
  rw [he']
  simp_rw [boundFiber_sum hR]

end Chowla02

namespace Chowla02
open Polynomial

variable {K : Type*} [Field K] {B D Z I J U T : K}

theorem crtQuot (hI : I * (B * (U * (D * T))^2 * Z^2) = 1) (hJ : T*J = 1)
    (V H : K) :
    Z ≠ 0 ∧ U ≠ 0 ∧ B*D^2 ≠ 0 ∧
      (-H/(B*D^2)/T^3)*V/Z^2 = -(J*(I*U^2*V*H)) := by
  have hz : Z ≠ 0 := by rintro rfl; simp at hI
  have hu : U ≠ 0 := by rintro rfl; simp at hI
  have ht : T ≠ 0 := by rintro rfl; simp at hJ
  have hb : B*D^2 ≠ 0 := by
    intro he
    rw [show B*(U*(D*T))^2*Z^2 = B*D^2 * (U*T*Z)^2 by ring,
      he, zero_mul, mul_zero] at hI
    exact zero_ne_one hI
  refine ⟨hz,hu,hb,?_⟩
  rw [div_div, div_mul_eq_mul_div, div_div,
    div_eq_iff (mul_ne_zero (mul_ne_zero hb (pow_ne_zero 3 ht)) (pow_ne_zero 2 hz))]
  calc
    -H*V = (-H*V) * (T*J) * (I * (B * (U * (D*T))^2 * Z^2)) := by
      rw [hI, hJ, mul_one, mul_one]
    _ = _ := by ring

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem crtFactor_derivative {P : (Polynomial 𝕂)} (φ : (Polynomial 𝕂) →+* K) (hp : φ P = 0) (U T : (Polynomial 𝕂)) :
    φ (derivative (U*(P*T))) = φ U * (φ (derivative P) * φ T) := by
  simp only [derivative_mul, map_add, map_mul, hp, zero_mul, mul_zero, zero_add, add_zero]

end Chowla02

namespace Chowla02
open Polynomial

variable {Y U D p E F : (Polynomial 𝕂)} {t : (Polynomial 𝕂) × (Polynomial 𝕂)}

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem basisValue_scale (E F U : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) :
    basisValue E F (U*t.1,U*t.2) = U^3 * basisValue E F t := by
  simp only [basisValue, mul_pow, mul_add, mul_assoc]

theorem crtTrim_dvd (hY : Y = U*D) (hc : IsCoprime D U) (E F : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) :
    Y ∣ basisValue E F (U*t.1,U*t.2) ↔ D ∣ basisValue E F t := by
  rw [hY, basisValue_scale]
  have hc' : IsCoprime D (U^3) := hc.pow_right
  constructor
  · intro hd
    exact hc'.dvd_of_dvd_mul_left ((dvd_mul_left D U).trans hd)
  · rintro ⟨B,hB⟩
    refine ⟨U^2*B, ?_⟩
    rw [hB]
    ring

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

noncomputable def crtPhaseBase (B H : (Polynomial 𝕂)) : (CrtBase (𝕂 := 𝕂)) := fun P =>
  if hi : Irreducible P then
    let _ : Fact (Irreducible P) := ⟨hi⟩
    (-(AdjoinRoot.mk P H)) / (AdjoinRoot.mk P B * (AdjoinRoot.mk P (derivative P))^2)
  else 0

variable {S : Finset (Polynomial 𝕂)} {P B H I U J E K : (Polynomial 𝕂)} {t : (Polynomial 𝕂) × (Polynomial 𝕂)}

theorem crtPhase_local (hP : P.Monic ∧ Irreducible P) (hp : P ∈ S)
    (hI : U*(∏ Q ∈ S, Q) ∣ I*(B*(derivative (U*(∏ Q ∈ S, Q)))^2*(W E K)^2)-1)
    (hJ : P ∣ crtCof S P*J-1)
    (hv : P ∣ basisValue E K t) (H : (Polynomial 𝕂)) :
    crtPart (crtPhaseBase B H) S t P E K =
      (standard 𝕂) (-res3 P (J*(I*U^2*derivative (basisValue E K t)*H))) ∧
      (¬P ∣ H → crtPhaseBase B H P ≠ 0) := by
  let _ : Fact (Irreducible P) := ⟨hP.2⟩
  let φ := AdjoinRoot.mk P
  have h0 : P ∣ U*(∏ Q ∈ S, Q) := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun Q => Q) hp) _
  have hi := (AdjoinRoot.mk_eq_zero (f := P)).mpr (h0.trans hI)
  have hj := (AdjoinRoot.mk_eq_zero (f := P)).mpr hJ
  have h := (AdjoinRoot.mk_eq_zero (f := P)).mpr hv
  simp only [map_sub, map_one, sub_eq_zero, map_mul, map_pow] at hi hj
  rw [← crtCof_mul hp, crtFactor_derivative φ (AdjoinRoot.mk_self (f := P))] at hi
  obtain ⟨hz,_,hb,he⟩ := crtQuot hi hj (φ (derivative (basisValue E K t))) (φ H)
  constructor
  · have hw : φ (W E K) = φ E * φ (derivative K) - φ (derivative E) * φ K := by
      rw [W, hasseDeriv_one, map_sub, map_mul, map_mul]
    simp only [basisValue, map_add, map_mul, map_pow] at h
    rw [crtPart, dite_eq_left hP]
    simp only [crtEval, crtLine, crtPhaseBase, dite_eq_left hP.2, crtRow]
    rw [← hw, ite_eq_left ⟨hz,h⟩]
    rw [basisValue_deriv, map_add, map_mul, map_mul, map_pow, map_pow] at he
    rw [he, AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, ← jetResidueChar_mk hP.1]
    simp only [map_mul, map_pow, basisValue_deriv, map_add, φ]
  · intro hH
    simp only [crtPhaseBase, dite_eq_left hP.2]
    exact div_ne_zero (neg_ne_zero.mpr (fun h1 => hH (AdjoinRoot.mk_eq_zero.mp h1))) hb

omit [CharP 𝕂 3] in
theorem crtPhase_off (hP : P.Monic ∧ Irreducible P)
    (hv : ¬P ∣ basisValue E K t) (Z : (CrtBase (𝕂 := 𝕂))) (S : Finset (Polynomial 𝕂)) :
    crtPart Z S t P E K = 0 := by
  let _ : Fact (Irreducible P) := ⟨hP.2⟩
  have hn : AdjoinRoot.mk P (basisValue E K t) ≠ 0 :=
    fun h => hv (AdjoinRoot.mk_eq_zero.mp h)
  simp only [basisValue, map_mul, map_add, map_pow] at hn
  rw [crtPart, dite_eq_left hP]
  simp only [crtEval, crtLine, crtRow, hn, and_false, ite_false]

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {S : Finset (Polynomial 𝕂)} {B H I U E K : (Polynomial 𝕂)} {t : (Polynomial 𝕂) × (Polynomial 𝕂)}

theorem crtPhase_zero (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hv : ¬(∏ P ∈ S, P) ∣ basisValue E K t) (Z : (CrtBase (𝕂 := 𝕂))) :
    crtValue Z S t E K = 0 := by
  have hx := mt (varShared_prod_dvd hS) hv
  push Not at hx
  obtain ⟨P,hp,h⟩ := hx
  exact prod_eq_zero hp (crtPhase_off (hS P hp) h Z S)

theorem crtPhase_prod (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hI : U*(∏ Q ∈ S, Q) ∣ I*(B*(derivative (U*(∏ Q ∈ S, Q)))^2*(W E K)^2)-1)
    (hv : (∏ P ∈ S, P) ∣ basisValue E K t) (H : (Polynomial 𝕂)) :
    crtValue (crtPhaseBase B H) S t E K =
      (standard 𝕂) (-res3 (∏ P ∈ S, P) (I*U^2*derivative (basisValue E K t)*H)) ∧
      ∀ P ∈ S, ¬P ∣ H → crtPhaseBase B H P ≠ 0 := by
  obtain ⟨J,hJ,hr⟩ := crtResidue hS 1
  simp only [pow_one] at hJ hr
  have hf (P : (Polynomial 𝕂)) (hp : P ∈ S) := crtPhase_local (hS P hp) hp hI (hJ P hp)
    ((dvd_prod_of_mem (fun Q => Q) hp).trans hv) H
  refine ⟨?_,fun P hp => (hf P hp).2⟩
  rw [crtValue, hr, ← sum_neg_distrib, crtAdd_product]
  exact prod_congr rfl fun P hp => (hf P hp).1

end Chowla02

namespace Chowla02
open Finset Polynomial
open scoped Classical

variable {S : Finset (Polynomial 𝕂)} {p q Y E K U M L I : (Polynomial 𝕂)} {t : (Polynomial 𝕂) × (Polynomial 𝕂)}

noncomputable def crtFront (Z Y p A V : (Polynomial 𝕂)) : ℂ :=
  (standard 𝕂) (-res3 ((Z*Y)^2) ((V /ₘ (p*Y))*A))

omit [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem crtFront_norm (Z Y p A V : (Polynomial 𝕂)) : ‖crtFront Z Y p A V‖ = 1 :=
  AddChar.norm_apply _ _

theorem crtPhase_split (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hU : U.Monic) (hY : Y = U*(∏ P ∈ S,P)) (hc : IsCoprime (∏ P ∈ S,P) U)
    (hI : Y ∣ I*(q^3*(p*derivative Y)^2*(W E K)^2*L^2*M^2)-1)
    (hv : Y ∣ basisValue E K (U*t.1,U*t.2)) (a b A : (Polynomial 𝕂)) :
    basisPhase (W E K) Y M L a b p I A E K (U*t.1,U*t.2) =
      crtFront (W E K) Y p A (basisValue E K (U*t.1,U*t.2)) *
        crtValue (crtPhaseBase (q^3*p^2*L^2*M^2) (W (M*L*p) (M*b-L*a))) S t E K := by
  let H := W (M*L*p) (M*b-L*a)
  have hy := (crtTrim_dvd hY hc E K t).mp hv
  have hi : Y ∣ I*(q^3*p^2*L^2*M^2*(derivative Y)^2*(W E K)^2)-1 := by
    convert hI using 1
    ring
  rw [hY] at hi
  have he := (crtPhase_prod hS hi hy H).1
  have hd : (∏ P ∈ S,P).Monic := monic_prod_of_monic S _ (fun P hp => (hS P hp).1)
  have hr :
      res3 Y (I*((U*t.1)^3*derivative E+(U*t.2)^3*derivative K)*H) =
      res3 (∏ P ∈ S,P) (I*U^2*derivative (basisValue E K t)*H) := by
    rw [hY, mul_comm U (∏ P ∈ S,P), ← res3_scale hd hU (I*U^2*derivative (basisValue E K t)*H),
      basisValue_deriv]
    congr 1
    ring
  simp only [basisPhase, crtFront]
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, hr, he]

end Chowla02

namespace Chowla06.Dual
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

structure Frame where
  N : ℕ
  j : ℕ
  δ : ℕ
  l : ℕ
  w : ℕ
  z : ℕ
  M : (Polynomial 𝕂)
  L : (Polynomial 𝕂)
  p : (Polynomial 𝕂)
  q : (Polynomial 𝕂)
  a : (Polynomial 𝕂)
  b : (Polynomial 𝕂)
  χ : AddChar (Polynomial.degreeLT 𝕂 N) ℂ
  hm : M.Monic
  hp : p.Monic
  hq : q.Monic
  ha : a.natDegree ≤ N + M.natDegree
  hzw : z+1 = l+w
  hδ : δ ≤ z
  hN : N < δ+j

namespace Frame
variable (D : Frame (𝕂 := 𝕂))

def modulus := (D.p * (D.M * D.q^3))^2

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem modulus_monic : D.modulus.Monic :=
  (D.hp.mul (D.hm.mul (D.hq.pow 3))).pow 2

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem modulus_degree :
    D.modulus.natDegree = 2*(D.p.natDegree+D.M.natDegree+3*D.q.natDegree) := by
  rw [modulus, natDegree_pow, D.hp.natDegree_mul (D.hm.mul (D.hq.pow 3)),
    D.hm.natDegree_mul (D.hq.pow 3),natDegree_pow,add_assoc]

def cell (E F : (Polynomial 𝕂)) : Finset (Polynomial 𝕂) × Finset (Polynomial 𝕂) :=
  (boundFiber D.modulus (D.l+1) D.δ E, boundFiber D.modulus (D.w+1) D.δ F)

theorem fiber_same {R E E' : (Polynomial 𝕂)} (hR : R ≠ 0) {m δ : ℕ}
    (h : E ∈ boundFiber R m δ E') :
    boundFiber R m δ E = boundFiber R m δ E' := by
  obtain ⟨hc,ht⟩ := (boundFiber_mem hR _ _ _ _).mp h
  have he := (boundFiber_coeff m δ E' E).mp ht
  ext T
  rw [boundFiber_mem hR, boundFiber_mem hR, boundFiber_coeff, boundFiber_coeff]
  have hu : R ∣ (T-E')-(T-E) := by rwa [show T-E'-(T-E) = E-E' by ring]
  exact and_congr (dvd_iff_dvd_of_dvd_sub hu).symm
    ⟨fun hx i hi => (hx i hi).trans (he i hi), fun hx i hi => (hx i hi).trans (he i hi).symm⟩

theorem cell_same {E F E' F' : (Polynomial 𝕂)} (he : E ∈ boundFiber D.modulus (D.l+1) D.δ E')
    (hf : F ∈ boundFiber D.modulus (D.w+1) D.δ F') : D.cell E F = D.cell E' F' :=
  Prod.ext (fiber_same D.modulus_monic.ne_zero he) (fiber_same D.modulus_monic.ne_zero hf)

theorem cell_spec {E F E' F' : (Polynomial 𝕂)} (h : D.cell E F = D.cell E' F') :
    (D.modulus ∣ E-E' ∧ (E-E').degree < ↑(D.l+1-D.δ)) ∧
    (D.modulus ∣ F-F' ∧ (F-F').degree < ↑(D.w+1-D.δ)) := by
  have he : E ∈ (D.cell E F).1 := (boundFiber_mem D.modulus_monic.ne_zero _ _ _ _).mpr (by simp)
  have hf : F ∈ (D.cell E F).2 := (boundFiber_mem D.modulus_monic.ne_zero _ _ _ _).mpr (by simp)
  rw [h] at he hf
  exact ⟨(boundFiber_mem D.modulus_monic.ne_zero _ _ _ _).mp he,
    (boundFiber_mem D.modulus_monic.ne_zero _ _ _ _).mp hf⟩

def size (Y : (Polynomial 𝕂)) := 2*(D.z+Y.natDegree)+(D.p*Y).natDegree

structure Limits (Y : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) : Prop where
  hy : Y.Monic
  hc : IsCoprime D.p Y
  hs : D.δ+D.j < D.size Y
  h₁ : t.1 = 0 ∨ 3*t.1.natDegree+D.l+D.j < D.size Y
  h₂ : t.2 = 0 ∨ 3*t.2.natDegree+D.w+D.j < D.size Y

structure Valid (Y E F A : (Polynomial 𝕂)) : Prop where
  hm : (W E F).Monic
  hd : (W E F).natDegree = D.z
  hl : E.natDegree ≤ D.l
  hw : F.natDegree ≤ D.w
  hc : IsCoprime (D.M*D.q^3) ((W E F*Y)^2*(D.p*Y))
  hi : (W E F*Y)^2 ∣ D.M*D.q^3*A-(D.M*X^D.N+D.a)

def hit (Y : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) (E F : (Polynomial 𝕂)) :=
  D.p*Y ∣ basisValue E F t ∧
    resTest (W E F*Y) D.q (basisValue E F t /ₘ (D.p*Y)) D.χ

def front (Y : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) (E F A : (Polynomial 𝕂)) :=
  crtFront (W E F) Y D.p A (basisValue E F t)

variable {Y E F A E' F' A' : (Polynomial 𝕂)} {t : (Polynomial 𝕂) × (Polynomial 𝕂)}

theorem transport (hl : D.Limits Y t) (h : D.Valid Y E F A)
    (h' : D.Valid Y E' F' A') (heq : D.cell E F = D.cell E' F')
    (hh : D.hit Y t E F) (hy' : Y ∣ basisValue E' F' t) :
    D.hit Y t E' F' ∧ D.front Y t E F A = D.front Y t E' F' A' := by
  obtain ⟨⟨he,hde⟩,hf,hdf⟩ := D.cell_spec heq
  have hpm : D.p ∣ D.modulus :=
    dvd_pow (dvd_mul_right _ _) (by decide : 2 ≠ 0)
  have hqm : (D.M*D.q^3)^2 ∣ D.modulus := pow_dvd_pow_of_dvd (dvd_mul_left _ _) _
  have hv : D.p ∣ basisValue E F t := (dvd_mul_right _ _).trans hh.1
  have hv' : D.p*Y ∣ basisValue E' F' t :=
    hl.hc.mul_dvd ((boundJet_dvd_iff (hpm.trans he) (hpm.trans hf) t.1 t.2).mp hv) hy'
  have hb := boundary_columns hl.hy (D.hp.mul hl.hy) h.hm h'.hm h.hd h'.hd
    h.hl h.hw h'.hl h'.hw hde hdf (hqm.trans he) (hqm.trans hf)
    D.hzw D.hδ D.hN (show D.size Y = _ from rfl) hl.hs hl.h₁ hl.h₂
  obtain ⟨he',ht⟩ := boundary_joint (h.hm.mul hl.hy) (h'.hm.mul hl.hy)
    D.hm D.hq (D.hp.mul hl.hy) (D.hp.mul hl.hy) h.hc h'.hc h.hi h'.hi hh.1 hv' D.ha hb D.χ
  refine ⟨⟨hv',ht.mp hh.2⟩,?_⟩
  rw [front,front,crtFront,crtFront,he']

end Frame
end
end Chowla06.Dual

namespace Chowla06.Dual.Frame
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

abbrev Cell := Finset (Polynomial 𝕂) × Finset (Polynomial 𝕂)
variable (D : Frame (𝕂 := 𝕂))

def occurs (Y : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) (C : (Cell (𝕂 := 𝕂))) (z : ℂ) : Prop :=
  ∃ E F A, D.Valid Y E F A ∧ D.cell E F = C ∧ D.hit Y t E F ∧ D.front Y t E F A = z

def coeff (Y : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) (C : (Cell (𝕂 := 𝕂))) : ℂ :=
  if h : ∃ z, D.occurs Y t C z then h.choose else 0

theorem coeff_bound (Y : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) (C : (Cell (𝕂 := 𝕂))) : ‖D.coeff Y t C‖ ≤ 1 := by
  unfold coeff
  split
  next h =>
    obtain ⟨E,F,A,_,_,_,he⟩ := h.choose_spec
    rw [← he, front, crtFront_norm]
  next => simp

variable {Y E F A U I : (Polynomial 𝕂)} {t : (Polynomial 𝕂) × (Polynomial 𝕂)} {S : Finset (Polynomial 𝕂)}

theorem coeff_on (hl : D.Limits Y t) (h : D.Valid Y E F A)
    (hy : Y ∣ basisValue E F t) :
    D.coeff Y t (D.cell E F) =
      if D.hit Y t E F then D.front Y t E F A else 0 := by
  unfold coeff
  split
  next hex =>
    obtain ⟨E',F',A',hv,hc,hh,he⟩ := hex.choose_spec
    obtain ⟨hh',hf⟩ := D.transport hl hv h hc hh hy
    rw [ite_eq_left hh', ← he, hf]
  next hn =>
    have hh : ¬D.hit Y t E F := fun ht => hn ⟨_,E,F,A,h,rfl,ht,rfl⟩
    rw [ite_eq_right hh]

def base : (CrtBase (𝕂 := 𝕂)) :=
  crtPhaseBase (D.q^3*D.p^2*D.L^2*D.M^2) (W (D.M*D.L*D.p) (D.M*D.b-D.L*D.a))

def raw (Y I A E F : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) : ℂ :=
  if D.hit Y t E F then basisPhase (W E F) Y D.M D.L D.a D.b D.p I A E F t else 0

def liftPair (U : (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) : (Polynomial 𝕂) × (Polynomial 𝕂) := (U*t.1,U*t.2)

theorem extend_row (hl : D.Limits Y (liftPair U t)) (h : D.Valid Y E F A)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hu : U.Monic) (hy : Y = U*(∏ P ∈ S,P)) (hc : IsCoprime (∏ P ∈ S,P) U)
    (hi : Y ∣ I*(D.q^3*(D.p*derivative Y)^2*(W E F)^2*D.L^2*D.M^2)-1) :
    D.raw Y I A E F (liftPair U t) =
      D.coeff Y (liftPair U t) (D.cell E F) * crtValue D.base S t E F := by
  by_cases hv : Y ∣ basisValue E F (liftPair U t)
  · rw [D.coeff_on hl h hv, raw]
    split
    · exact crtPhase_split hS hu hy hc hi hv D.a D.b A
    · exact (zero_mul _).symm
  · have hd : ¬(∏ P ∈ S,P) ∣ basisValue E F t :=
      mt (crtTrim_dvd hy hc E F t).mpr hv
    have hh : ¬D.hit Y (liftPair U t) E F :=
      fun ht => hv ((dvd_mul_left _ _).trans ht.1)
    rw [raw, ite_eq_right hh, crtPhase_zero hS hd, mul_zero]

def series (S : Finset (CrtIndex (𝕂 := 𝕂))) (J : (CrtIndex (𝕂 := 𝕂)) → Finset (Polynomial 𝕂)) (U : (Polynomial 𝕂))
    (t : (Polynomial 𝕂) × (Polynomial 𝕂)) : ℂ :=
  crtSeries D.base S J
    (fun i => D.coeff (U*i.2) (liftPair U i.1) (D.cell t.1 t.2)) t.1 t.2

theorem series_on {r v x y : ℕ} {T : Finset (CrtIndex (𝕂 := 𝕂))} {J : (CrtIndex (𝕂 := 𝕂)) → Finset (Polynomial 𝕂)}
    (ht : ∀ i ∈ T, CrtValid r v x y D.base D.modulus i (J i)) (U B C : (Polynomial 𝕂)) :
    CrtSeriesOn r v x y D.l D.w D.δ D.modulus B C (D.series T J U) := by
  refine ⟨D.base,T,J,fun i => D.coeff (U*i.2) (liftPair U i.1) (D.cell B C),
    ht, fun _ _ => D.coeff_bound _ _ _,?_⟩
  intro E he F hf
  dsimp only [series]
  rw [D.cell_same he hf]

theorem series_eq {r v x y : ℕ} {T : Finset (CrtIndex (𝕂 := 𝕂))} {J : (CrtIndex (𝕂 := 𝕂)) → Finset (Polynomial 𝕂)}
    (ht : ∀ i ∈ T, CrtValid r v x y D.base D.modulus i (J i))
    (hu : U.Monic) (inv aux : (CrtIndex (𝕂 := 𝕂)) → (Polynomial 𝕂))
    (hdata : ∀ i ∈ T, D.Limits (U*i.2) (liftPair U i.1) ∧
      D.Valid (U*i.2) E F (aux i) ∧ IsCoprime i.2 U ∧
      U*i.2 ∣ inv i*(D.q^3*(D.p*derivative (U*i.2))^2*(W E F)^2*D.L^2*D.M^2)-1) :
    D.series T J U (E,F) =
      ∑ i ∈ T, D.raw (U*i.2) (inv i) (aux i) E F (liftPair U i.1) := by
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hl,hv,hc,hI⟩ := hdata i hi
  have hy := (ht i hi).hY
  exact (D.extend_row hl hv (S := J i)
    (fun P hp => ⟨((ht i hi).hp P hp).1,((ht i hi).hp P hp).2.1⟩) hu
    (congrArg (U*·) hy) (by rwa [← hy]) hI).symm

end
end Chowla06.Dual.Frame

namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

variable {n d e r k l w q u δ a v b : ℕ} {R : (Polynomial 𝕂)}

theorem mass_long (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : q ≤ 6*k) (hs : 200*n ≤ r*r)
    (hw : l+w = wideA n d e r+1) (hl : l ≤ w) (hu : u ≤ wideV d e r)
    (hy : 0 < coeffLen n d e r k w u)
    (G : (Polynomial 𝕂) × (Polynomial 𝕂) → ℂ)
    (hR : R ≠ 0) (hc : δ+R.natDegree = boundCost n d e r k q)
    (hrep : ∀ (X : Polynomial.degreeLT 𝕂 (l+1)) (Y : Polynomial.degreeLT 𝕂 (w+1)),
      CrtSeriesOn r (wideV d e r-u) (coeffLen n d e r k l u) (coeffLen n d e r k w u)
        l w δ R X.val Y.val G) :
    (∑ t ∈ columnBox (𝕂 := 𝕂) l w, ‖G t‖) * (Fintype.card 𝕂)^(2*r) ≤
      (Fintype.card 𝕂 : ℝ)^(wideA n d e r+(wideV d e r-u)+(w-l+2)/3) := by
  let b := (w-l+2)/3
  let v := wideV d e r-u
  have hsq : (∑ t ∈ columnBox (𝕂 := 𝕂) l w, ‖G t‖^2) ≤
      (Fintype.card 𝕂 : ℝ)^(l+w+2)*((Fintype.card 𝕂)^(2*v+2*b)/(Fintype.card 𝕂)^(5*r)) := by
    apply varColumns_energy hR δ
    intro X Y
    obtain ⟨T,F,he',hf⟩ := crtSeriesOn_expand hR (hrep X Y)
    rw [he']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (le_div_iff₀ (by positivity)).mpr
    apply varLocal_total H he hr hk hq hs hw hl hu hy T F
    intro z hz _
    obtain ⟨g,h,I,J,ξ,ζ,f,h'⟩ := hf z hz
    refine ⟨g,h,I,J,R,ξ,ζ,f,?_⟩
    simp only [wideFreq, ← hc, ← Nat.sub_sub]
    exact h'
  rw [add_assoc (wideA n d e r)]
  apply varLift_square (b := 0) (by omega) hw
  rw [mul_zero, pow_zero, one_mul, add_zero, mul_add 2 v b, two_mul (l+w+2),
    pow_add _ (l+w+2),mul_assoc]
  have h := sq_sum_le_card_mul_sum_sq (s := columnBox (𝕂 := 𝕂) l w) (f := fun t => ‖G t‖)
  rw [columnBox_card,Nat.cast_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left hsq (by positivity))

theorem mass_short (hr : 3 ≤ r) (hw : l+w = a+1)
    (G : (Polynomial 𝕂) × (Polynomial 𝕂) → ℂ)
    (h : ∀ t ∈ columnBox (𝕂 := 𝕂) l w, ‖G t‖ * (Fintype.card 𝕂)^(3*r) ≤ (Fintype.card 𝕂 : ℝ)^(v+b)) :
    (∑ t ∈ columnBox (𝕂 := 𝕂) l w, ‖G t‖) * (Fintype.card 𝕂)^(2*r) ≤ (Fintype.card 𝕂 : ℝ)^(a+v+b) := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (Fintype.card 𝕂)^r)
  rw [mul_assoc, ← pow_add, show 2*r+r = 3*r by omega,sum_mul]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,columnBox_card,Nat.cast_pow,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (card_one 𝕂).le (by omega)

omit [CharP 𝕂 3] in
theorem mass_degrees {U : Finset (Polynomial 𝕂)} (hu : ∀ P ∈ U, P.natDegree ≤ v)
    (g : (Polynomial 𝕂) → ℝ) (hg : ∀ P ∈ U, g P ≤ (Fintype.card 𝕂 : ℝ)^(a+(v-P.natDegree)+b)) :
    (∑ P ∈ U, g P) ≤ ((v+1:ℕ):ℝ) * (Fintype.card 𝕂 : ℝ)^(a+v+b+1) := by
  have he : ∑ P ∈ U, g P =
      ∑ i ∈ range (v+1), ∑ P ∈ U.filter (fun P => P.natDegree = i), g P := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun P hp => ?_
    simp [Nat.lt_succ_of_le (hu P hp)]
  rw [he]
  have ht (i : ℕ) (hi : i ∈ range (v+1)) :
      ∑ P ∈ U.filter (fun P => P.natDegree = i), g P ≤ (Fintype.card 𝕂 : ℝ)^(a+v+b+1) := by
    let S := U.filter (fun P => P.natDegree = i)
    have hc : S.card ≤ (Fintype.card 𝕂)^(i+1) := by
      rw [← basisBox_card]
      apply card_le_card
      exact fun P hp => (basisBox_mem _ _).mpr (degree_le_natDegree.trans_lt
        (by rw [(mem_filter.mp hp).2, Nat.cast_lt]; omega))
    have h' (P : (Polynomial 𝕂)) (hp : P ∈ S) : g P ≤ (Fintype.card 𝕂 : ℝ)^(a+(v-i)+b) := by
      obtain ⟨hP,hpi⟩ := mem_filter.mp hp
      exact (hg _ hP).trans_eq (by rw [hpi])
    refine (sum_le_sum h').trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_eq ?_
    have := mem_range.mp hi
    rw [Nat.cast_pow, ← pow_add, show i+1+(a+(v-i)+b) = a+v+b+1 by omega]
  exact (sum_le_sum ht).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

theorem mass_lift {U S : Finset (Polynomial 𝕂)} (hb : 3*b ≤ w-l+2)
    (hu : ∀ P ∈ U, P.natDegree ≤ v)
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E F : (Polynomial 𝕂), W E F = Z ∧ E.natDegree = l ∧ F.natDegree = w)
    (f : (Polynomial 𝕂) → ℂ) (G : (Polynomial 𝕂) → (Polynomial 𝕂) × (Polynomial 𝕂) → ℂ)
    (hrep : ∀ Z ∈ S, ∀ t : (Polynomial 𝕂) × (Polynomial 𝕂), W t.1 t.2 = Z → t.1.natDegree = l →
      t.2.natDegree = w → f Z = ∑ P ∈ U, G P t)
    (h : ∀ P ∈ U, (∑ t ∈ columnBox (𝕂 := 𝕂) l w, ‖G P t‖)*(Fintype.card 𝕂)^(2*r) ≤
      (Fintype.card 𝕂 : ℝ)^(a+(v-P.natDegree)+b)) :
    (∑ Z ∈ S, ‖f Z‖)*(Fintype.card 𝕂)^(2*r) ≤ ((v+1:ℕ):ℝ) * (Fintype.card 𝕂 : ℝ)^(a+v+1) := by
  have hm := basisCopies_sum hb hS (fun Z => ‖f Z‖)
    (fun t => ∑ P ∈ U, ‖G P t‖) (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    (fun Z hz t ht he hf => by rw [hrep Z hz t ht he hf]; exact norm_sum_le _ _)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (Fintype.card 𝕂)^b)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
  rw [sum_comm, sum_mul, mul_left_comm ((Fintype.card 𝕂 : ℝ)^b) _ ((Fintype.card 𝕂 : ℝ)^(a+v+1)),← pow_add,
    show b+(a+v+1) = a+v+b+1 by omega]
  exact mass_degrees hu _ h

end
end Chowla06.Dual

namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

variable {r v b x y g h L K : ℕ} {B : (CrtBase (𝕂 := 𝕂))} {R : (Polynomial 𝕂)}
  {T : Finset (CrtIndex (𝕂 := 𝕂))} {J : (CrtIndex (𝕂 := 𝕂)) → Finset (Polynomial 𝕂)}

omit [CharP 𝕂 3] in
theorem local_unit (B : (CrtBase (𝕂 := 𝕂))) (I : Finset (Polynomial 𝕂)) (t : (Polynomial 𝕂) × (Polynomial 𝕂)) (E F : (Polynomial 𝕂)) :
    ‖crtValue B I t E F‖ ≤ 1 := by
  rw [crtValue, norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun P _ => ?_
  unfold crtPart
  split
  · rename_i hP
    let _ := crtField hP.1
    dsimp only [crtEval,crtLine,crtRow]
    split
    · rw [AddChar.norm_apply]
    · simp
  · simp

omit [CharP 𝕂 3] in
theorem second_zero {i : (CrtIndex (𝕂 := 𝕂))} {I : Finset (Polynomial 𝕂)}
    (hv : CrtValid r v x 0 B R i I) : i.1.2 = 0 := by
  by_contra hn
  have hz := (basisBox_mem _ _).mp (mem_product.mp hv.ht).2
  exact Nat.not_lt_zero _ ((natDegree_lt_iff_degree_lt hn).mpr hz)

theorem zero_sum {n : ℕ} (H : VarBudget r v b x 0 g h L K) (hr : 100 ≤ r)
    (hs : 200*n ≤ r*r) (hx : x ≤ n)
    (ht : ∀ i ∈ T, CrtValid r v x 0 B R i (J i))
    (hn : ∀ i ∈ T, i.1 ≠ (0,0))
    (p : (CrtIndex (𝕂 := 𝕂)) → ℂ) (hp : ∀ i ∈ T, ‖p i‖ ≤ 1)
    {E : (Polynomial 𝕂)} (hE : E ≠ 0) (he : E.natDegree ≤ n) (F : (Polynomial 𝕂)) :
    ‖crtSeries B T J p E F‖ * (Fintype.card 𝕂)^(3*r) ≤ (Fintype.card 𝕂 : ℝ)^(v+b) := by
  let A := T.image Prod.snd
  let i₀ := fun z : (Polynomial 𝕂) × (Polynomial 𝕂) => ((z.1,(0:(Polynomial 𝕂))),z.2)
  let φ := fun z => if i₀ z ∈ T then p (i₀ z) * crtValue B (J (i₀ z)) (i₀ z).1 E F else 0
  have hA : ∀ Y ∈ A, bandEligible r Y := by
    intro Y hY
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hY
    exact ⟨J i,(ht i hi).hY,(ht i hi).hp⟩
  have eq : crtSeries B T J p E F = ∑ z ∈ basisBox (𝕂 := 𝕂) x ×ˢ A, φ z := by
    have hu : (∑ z ∈ basisBox (𝕂 := 𝕂) x ×ˢ A, φ z) =
        ∑ z ∈ (basisBox (𝕂 := 𝕂) x ×ˢ A).filter (fun z => i₀ z ∈ T),
          p (i₀ z) * crtValue B (J (i₀ z)) (i₀ z).1 E F := (sum_filter _ _).symm
    rw [hu]
    symm
    refine sum_bij (fun z _ => i₀ z) (fun _ hz => (mem_filter.mp hz).2) ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ _ _ heq => Prod.ext (congrArg (fun i : (CrtIndex (𝕂 := 𝕂)) => i.1.1) heq)
        (congrArg (fun i : (CrtIndex (𝕂 := 𝕂)) => i.2) heq)
    · intro i hi
      have hij : i₀ (i.1.1,i.2) = i :=
        Prod.ext (Prod.ext rfl (second_zero (ht i hi)).symm) rfl
      exact ⟨(i.1.1,i.2),mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (ht i hi).ht).1,
        mem_image_of_mem Prod.snd hi⟩,by rw [hij]; exact hi⟩,hij⟩
  rw [eq]
  apply varSingle_save H hr hs hx hE he hA
  · intro z _ hz
    dsimp only [φ] at hz
    split at hz
    next hi =>
      have hv := ht _ hi
      refine ⟨fun heq => hn _ hi (Prod.ext heq rfl),?_⟩
      have hd : (∏ P ∈ J (i₀ z),P) ∣ basisValue E F (i₀ z).1 := by
        by_contra h
        rw [crtPhase_zero (fun P hP => ⟨(hv.hp P hP).1,(hv.hp P hP).2.1⟩) h, mul_zero] at hz
        exact hz rfl
      rw [← hv.hY] at hd
      simpa only [i₀, basisValue, zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero] using hd
    next => exact (hz rfl).elim
  · intro z _
    dsimp only [φ]
    split
    next hi =>
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hp _ hi)).trans (local_unit _ _ _ _ _)
    next => simp

end
end Chowla06.Dual

namespace Chowla06.Dual
open Chowla02 Polynomial Finset
open scoped Classical
noncomputable section

variable {r v x y : ℕ} {B : (CrtBase (𝕂 := 𝕂))} {R : (Polynomial 𝕂)} {T : Finset (CrtIndex (𝕂 := 𝕂))}

def IndexOK (r v x y : ℕ) (B : (CrtBase (𝕂 := 𝕂))) (R : (Polynomial 𝕂)) (i : (CrtIndex (𝕂 := 𝕂))) : Prop :=
  i.1 ≠ (0,0) ∧ i.1 ∈ basisBox (𝕂 := 𝕂) x ×ˢ basisBox (𝕂 := 𝕂) y ∧ i.2.natDegree = v ∧
  ∃ S : Finset (Polynomial 𝕂), i.2 = ∏ P ∈ S,P ∧
    ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ IsCoprime P R ∧ B P ≠ 0

def restore (U : (Polynomial 𝕂)) (j : (CrtIndex (𝕂 := 𝕂))) : (CrtIndex (𝕂 := 𝕂)) := (Frame.liftPair U j.1, U*j.2)

structure Reduced (r v x y : ℕ) (B : (CrtBase (𝕂 := 𝕂))) (R U : (Polynomial 𝕂)) (j : (CrtIndex (𝕂 := 𝕂)))
    (I : Finset (Polynomial 𝕂)) : Prop where
  hm : U.Monic
  hd : U.natDegree ≤ v
  hc : IsCoprime j.2 U
  hn : j.1 ≠ (0,0)
  valid : CrtValid r (v-U.natDegree) (x-U.natDegree) (y-U.natDegree) B R j I

theorem trim_one {i : (CrtIndex (𝕂 := 𝕂))} (hi : IndexOK r v x y B R i) :
    ∃ U j I, restore U j = i ∧ Reduced r v x y B R U j I := by
  rcases i with ⟨⟨c,d⟩,Y⟩
  obtain ⟨hne,hbox,hy,S,hprod,hS⟩ := hi
  change Y.natDegree = v at hy
  obtain ⟨T,D,U,A,c₀,d₀,_,hD,_,_,_,hA,hY,hu,ha,hc,h₁,h₂,hbox',hn⟩ :=
    countTrim_pair (fun P hP => ⟨(hS P hP).1,(hS P hP).2.1⟩) hprod
      (show (c,d) ∈ basisBox (𝕂 := 𝕂) x ×ˢ basisBox (𝕂 := 𝕂) y from hbox)
  have hv : U.natDegree+A.natDegree = v := by rwa [← hu.natDegree_mul ha,← hY]
  have hs (P : (Polynomial 𝕂)) (hp : P ∈ D) : P ∈ S := sdiff_subset (hD ▸ hp : P ∈ S \ T)
  refine ⟨U,((c₀,d₀),A),D,Prod.ext (Prod.ext h₁.symm h₂.symm) hY.symm,?_⟩
  refine ⟨hu,by omega,hc.symm,?_,hbox',hA,?_,?_,?_,?_,hn⟩
  · intro he
    have he' : (c₀,d₀) = ((0:(Polynomial 𝕂)),0) := he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
    apply hne
    exact Prod.ext (h₁.trans (mul_zero _)) (h₂.trans (mul_zero _))
  · rw [← hA]
    omega
  · intro P hp
    obtain ⟨hm,hi,hd,_⟩ := hS _ (hs P hp)
    exact ⟨hm,hi,hd⟩
  · exact fun P hp => (hS _ (hs P hp)).2.2.2.1
  · exact fun P hp => (hS _ (hs P hp)).2.2.2.2

theorem trim_partition (ht : ∀ i ∈ T, IndexOK r v x y B R i) :
    ∃ (U : Finset (Polynomial 𝕂)) (A : (Polynomial 𝕂) → Finset (CrtIndex (𝕂 := 𝕂))) (I : (Polynomial 𝕂) → (CrtIndex (𝕂 := 𝕂)) → Finset (Polynomial 𝕂)),
      (∀ P ∈ U, P.Monic ∧ P.natDegree ≤ v) ∧
      (∀ P ∈ U, ∀ j ∈ A P, restore P j ∈ T ∧ Reduced r v x y B R P j (I P j)) ∧
      ∀ f : (CrtIndex (𝕂 := 𝕂)) → ℂ, ∑ i ∈ T, f i = ∑ P ∈ U, ∑ j ∈ A P, f (restore P j) := by
  choose! cut red sub h using (fun i hi => trim_one (ht i hi))
  let U := T.image cut
  let A := fun P => (T.filter fun i => cut i = P).image red
  have hu (P : (Polynomial 𝕂)) (hp : P ∈ U) : P.Monic ∧ P.natDegree ≤ v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨(h i hi).2.hm,(h i hi).2.hd⟩
  have ha (P : (Polynomial 𝕂)) (j : (CrtIndex (𝕂 := 𝕂))) (hj : j ∈ A P) :
      restore P j ∈ T ∧ Reduced r v x y B R P j (sub (restore P j)) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hit,rfl⟩ := mem_filter.mp hi
    rw [(h i hit).1]
    exact ⟨hit,(h i hit).2⟩
  refine ⟨U,A,fun P j => sub (restore P j),hu,fun P _ => ha P,?_⟩
  intro f
  rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ T, cut i ∈ U from
    fun i hi => mem_image_of_mem cut hi) f]
  refine sum_congr rfl fun P _ => ?_
  have he (i : (CrtIndex (𝕂 := 𝕂))) (hi : i ∈ T.filter (fun j => cut j = P)) :
      restore P (red i) = i := by
    obtain ⟨hit,rfl⟩ := mem_filter.mp hi
    exact (h i hit).1
  have hinj : Set.InjOn red (↑(T.filter (fun i => cut i = P)) : Set (CrtIndex (𝕂 := 𝕂))) :=
    fun i hi j hj e => (he i hi).symm.trans ((congrArg (restore P) e).trans (he j hj))
  unfold A
  rw [sum_image hinj]
  exact sum_congr rfl fun i hi => congrArg f (he i hi).symm

end
end Chowla06.Dual

namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

structure Layer (D : Frame (𝕂 := 𝕂)) (n d e r k : ℕ) : Prop where
  wind : Window n d e r
  order : e ≤ d
  hr : 100 ≤ r
  hk : k = r/1000
  hq : D.q.natDegree ≤ 6*k
  hs : 200*n ≤ r*r
  hw : D.l+D.w = wideA n d e r+1
  hl : D.l ≤ D.w
  cost : D.δ + D.modulus.natDegree = boundCost n d e r k D.q.natDegree

namespace Frame
variable (D : Frame (𝕂 := 𝕂))

def clipped (T : Finset (CrtIndex (𝕂 := 𝕂))) (J : (CrtIndex (𝕂 := 𝕂)) → Finset (Polynomial 𝕂)) (U : (Polynomial 𝕂))
    (t : (Polynomial 𝕂) × (Polynomial 𝕂)) : ℂ :=
  if t.1 ≠ 0 ∧ t.1.natDegree ≤ D.l then D.series T J U t else 0

def entry (E F : (Polynomial 𝕂)) (i : (CrtIndex (𝕂 := 𝕂))) (I A : (Polynomial 𝕂)) :=
  D.raw i.2 I A E F i.1

def ready (E F : (Polynomial 𝕂)) (i : (CrtIndex (𝕂 := 𝕂))) (I A : (Polynomial 𝕂)) : Prop :=
  D.Limits i.2 i.1 ∧ D.Valid i.2 E F A ∧
    i.2 ∣ I*(D.q^3*(D.p*derivative i.2)^2*(W E F)^2*D.L^2*D.M^2)-1

end Frame

variable {D : Frame (𝕂 := 𝕂)} {n d e r k : ℕ} {T : Finset (CrtIndex (𝕂 := 𝕂))}
  {J : (CrtIndex (𝕂 := 𝕂)) → Finset (Polynomial 𝕂)} {U : (Polynomial 𝕂)}

theorem Layer.single (H : Layer D n d e r k) (hu : U.natDegree ≤ wideV d e r)
    (ht : ∀ i ∈ T, Reduced r (wideV d e r)
      (coeffLen n d e r k D.l 0) (coeffLen n d e r k D.w 0) D.base D.modulus U i (J i)) :
    (∑ t ∈ columnBox (𝕂 := 𝕂) D.l D.w, ‖D.clipped T J U t‖)*(Fintype.card 𝕂)^(2*r) ≤
      (Fintype.card 𝕂 : ℝ)^(wideA n d e r+(wideV d e r-U.natDegree)+(D.w-D.l+2)/3) := by
  have hv (i : (CrtIndex (𝕂 := 𝕂))) (hi : i ∈ T) :
      CrtValid r (wideV d e r-U.natDegree)
        (coeffLen n d e r k D.l U.natDegree) (coeffLen n d e r k D.w U.natDegree)
        D.base D.modulus i (J i) := (ht i hi).valid
  rcases Nat.eq_zero_or_pos (coeffLen n d e r k D.w U.natDegree) with hy|hy
  · have hB := VarBudget.of_window H.wind H.order H.hr H.hk H.hq H.hw H.hl hu
      (Nat.zero_le _) (Nat.zero_le _)
    rw [hy] at hB
    have h0 (i : (CrtIndex (𝕂 := 𝕂))) (hi : i ∈ T) :
        CrtValid r (wideV d e r-U.natDegree) (coeffLen n d e r k D.l U.natDegree) 0
          D.base D.modulus i (J i) := by rw [← hy]; exact hv i hi
    have hz : D.l ≤ n := by
      have h := H.hw
      unfold wideA a s Window.v at h
      have hpos := H.wind.pos
      have := H.wind.budget
      omega
    apply mass_short (by have := H.hr; omega) H.hw
    intro t _
    rw [Frame.clipped]
    split
    next h =>
      exact zero_sum hB H.hr H.hs (H.wind.varSizes D.l U.natDegree 0 D.q.natDegree k).2.1
        h0 (fun i hi => (ht i hi).hn) _ (fun _ _ => D.coeff_bound _ _ _)
        h.1 (h.2.trans hz) t.2
    next => rw [norm_zero,zero_mul]; positivity
  · have hpoint (t : (Polynomial 𝕂) × (Polynomial 𝕂)) : ‖D.clipped T J U t‖ ≤ ‖D.series T J U t‖ := by
      unfold Frame.clipped
      split
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _
    refine (mul_le_mul_of_nonneg_right (sum_le_sum (s := columnBox (𝕂 := 𝕂) D.l D.w)
      (fun t _ => hpoint t)) (by positivity : (0:ℝ) ≤ (Fintype.card 𝕂)^(2*r))).trans ?_
    exact mass_long H.wind H.order H.hr H.hk H.hq H.hs H.hw H.hl hu hy _
      D.modulus_monic.ne_zero H.cost (fun X Y => D.series_on hv U X.val Y.val)

theorem Layer.aggregate (H : Layer D n d e r k) {S : Finset (Polynomial 𝕂)}
    (ht : ∀ i ∈ T, IndexOK r (wideV d e r) (coeffLen n d e r k D.l 0)
      (coeffLen n d e r k D.w 0) D.base D.modulus i)
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ ∃ E F : (Polynomial 𝕂), W E F = Z ∧ E.natDegree = D.l ∧ F.natDegree = D.w)
    (f : (Polynomial 𝕂) → ℂ)
    (hrep : ∀ Z ∈ S, ∀ E F : (Polynomial 𝕂), W E F = Z → E.natDegree = D.l → F.natDegree = D.w →
      ∃ I A : (CrtIndex (𝕂 := 𝕂)) → (Polynomial 𝕂), (∀ i ∈ T, D.ready E F i (I i) (A i)) ∧
        f Z = ∑ i ∈ T, D.entry E F i (I i) (A i)) :
    (∑ Z ∈ S, ‖f Z‖)*(Fintype.card 𝕂)^(2*r) ≤
      ((wideV d e r+1:ℕ):ℝ)*(Fintype.card 𝕂 : ℝ)^(wideA n d e r+wideV d e r+1) := by
  obtain ⟨V,B,J,hV,hB,hf⟩ := trim_partition ht
  apply mass_lift (b := (D.w-D.l+2)/3) (U := V) (by omega)
    (fun P hp => (hV P hp).2) hS f (fun P => D.clipped (B P) (J P) P)
  · intro Z hz t he hl hw
    obtain ⟨I,A,hdata,heq⟩ := hrep Z hz t.1 t.2 he hl hw
    rw [heq,hf]
    refine sum_congr rfl fun P hp => ?_
    have hE : t.1 ≠ 0 := (basis_ne (hS Z hz).1 he).1
    rw [Frame.clipped,ite_eq_left ⟨hE,hl.le⟩]
    symm
    refine D.series_eq (fun i hi => (hB P hp i hi).2.valid)
      (hV P hp).1 (fun i => I (restore P i)) (fun i => A (restore P i)) ?_
    intro i hi
    obtain ⟨hmem,hr⟩ := hB P hp i hi
    obtain ⟨hm,hv,hI⟩ := hdata _ hmem
    exact ⟨hm,hv,hr.hc,hI⟩
  · exact fun P hp => H.single (hV P hp).2 (fun i hi => (hB P hp i hi).2)

end
end Chowla06.Dual

namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

def asMonic (P : (Polynomial 𝕂)) : {p : (Polynomial 𝕂) // p.Monic} :=
  if h : P.Monic then ⟨P,h⟩ else ⟨1,monic_one⟩

omit [Fintype 𝕂] [CharP 𝕂 3] in
theorem asMonic_of_monic {P : (Polynomial 𝕂)} (h : P.Monic) : asMonic P = ⟨P,h⟩ := by
  rw [asMonic, dite_eq_left h]

namespace Frame
variable (D : Frame (𝕂 := 𝕂))

def remSum (Y Z : (Polynomial 𝕂)) := dualRemainder D.p D.M D.L D.a D.b (asMonic Z,asMonic Y) D.χ

def params (x y : ℕ) := ((basisBox (𝕂 := 𝕂) x) ×ˢ (basisBox (𝕂 := 𝕂) y)).erase ((0:(Polynomial 𝕂)),(0:(Polynomial 𝕂)))

def inputs (x y : ℕ) (Y : Finset (Polynomial 𝕂)) := params (𝕂 := 𝕂) x y ×ˢ Y

structure RightBand (r v : ℕ) (Y : (Polynomial 𝕂)) : Prop where
  hm : Y.Monic
  hd : Y.natDegree = v
  hp : IsCoprime D.p Y
  primes : ∃ I : Finset (Polynomial 𝕂), Y = ∏ P ∈ I,P ∧
    ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧
      IsCoprime P D.modulus ∧ D.base P ≠ 0

structure Denom (Z Y : (Polynomial 𝕂)) : Prop where
  sep : IsCoprime (Z*Y) (derivative (Z*Y))
  left : IsCoprime (Z*Y) D.M
  right : IsCoprime Y D.L
  axis : IsCoprime (Z*Y) (D.p*D.q)
  small : IsCoprime (D.M*D.q^3) D.p

structure Freq : Prop where
  hp : D.p.natDegree ≤ D.j
  hn : D.j + 3*D.q.natDegree ≤ D.N
  hχ : ∀ x : Polynomial.degreeLT 𝕂 D.N, (∃ v : (Polynomial 𝕂), v.degree < ↑D.j ∧ x.val = D.q^3*v) → D.χ x = 1

variable {D} {x y r v : ℕ} {E F Y Z : (Polynomial 𝕂)} {S : Finset (Polynomial 𝕂)}

omit [CharP 𝕂 3] in
theorem right_indices (hs : ∀ Y ∈ S, D.RightBand r v Y) (x y : ℕ) :
    ∀ i ∈ inputs x y S, IndexOK r v x y D.base D.modulus i := by
  intro i hi
  obtain ⟨ht,hy⟩ := mem_product.mp hi
  obtain ⟨hn,hb⟩ := mem_erase.mp ht
  exact ⟨hn,hb,(hs _ hy).hd,(hs _ hy).primes⟩

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem Denom.both (h : D.Denom Z Y) :
    IsCoprime (D.M*D.q^3) ((Z*Y)^2*(D.p*Y)) := by
  have ht : IsCoprime (D.M*D.q^3) (Z*Y) :=
    h.left.symm.mul_left h.axis.of_mul_right_right.symm.pow_left
  exact ht.pow_right.mul_right (h.small.mul_right ht.of_mul_right_right)

theorem nonzero_value {t : (Polynomial 𝕂) × (Polynomial 𝕂)} (hz : W E F ≠ 0) :
    basisValue E F t ≠ 0 ↔ t ≠ (0,0) := by
  constructor
  · rintro h rfl
    exact h (by simp [basisValue])
  · intro h he
    apply h
    apply basis_unique hz rfl
    change basisValue E F t = basisValue E F (0,0)
    rw [he]
    simp [basisValue]

theorem raw_sum (hz : W E F ≠ 0) (hxy : basisParams E F
    (basisLength (W E F) Y D.p D.j) = basisBox (𝕂 := 𝕂) x ×ˢ basisBox (𝕂 := 𝕂) y)
    (I A : (Polynomial 𝕂)) :
    (∑ t ∈ basisSet (W E F) Y D.p D.q E F D.j D.χ,
      basisPhase (W E F) Y D.M D.L D.a D.b D.p I A E F t) =
      ∑ t ∈ params x y, D.raw Y I A E F t := by
  have hf : basisSet (W E F) Y D.p D.q E F D.j D.χ =
      (params x y).filter (fun t => D.hit Y t E F) := by
    ext t
    rw [basisSet,hxy,params,mem_filter,mem_filter,mem_erase]
    dsimp only [hit]
    rw [nonzero_value hz]
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩
  rw [hf,sum_filter]
  rfl

theorem raw_one (hf : D.Freq) (hz : (W E F).Monic) (hd : (W E F).natDegree = D.z)
    (he : E.natDegree = D.l) (hw : F.natDegree = D.w) (hmod : D.l % 3 ≠ D.w % 3)
    (hy : D.RightBand r v Y) (hc : D.Denom (W E F) Y)
    (hxy : basisParams E F (basisLength (W E F) Y D.p D.j) = basisBox (𝕂 := 𝕂) x ×ˢ basisBox (𝕂 := 𝕂) y)
    (hlimit : ∀ t ∈ params x y, D.Limits Y t) :
    ∃ I A : (Polynomial 𝕂), (∀ t ∈ params x y, D.ready E F (t,Y) I A) ∧
      D.remSum Y (W E F) = ∑ t ∈ params x y, D.raw Y I A E F t := by
  have hdeg : E.natDegree % 3 ≠ F.natDegree % 3 := by rwa [he,hw]
  obtain ⟨I,A,hi,ha,hval⟩ := dualRemainder_basis hz hy.hm D.hp hc.sep hc.left
    hc.right hc.axis rfl hdeg D.a D.b D.χ hf.hp hf.hn hf.hχ
  refine ⟨I,A,fun t ht => ⟨hlimit _ ht,⟨hz,hd,he.le,hw.le,hc.both,ha⟩,hi⟩,?_⟩
  rw [remSum,asMonic_of_monic hz,asMonic_of_monic hy.hm,hval]
  exact raw_sum hz.ne_zero hxy I A

theorem raw_many (hf : D.Freq) (hz : (W E F).Monic) (hd : (W E F).natDegree = D.z)
    (he : E.natDegree = D.l) (hw : F.natDegree = D.w) (hmod : D.l % 3 ≠ D.w % 3)
    (hy : ∀ Y ∈ S, D.RightBand r v Y) (hc : ∀ Y ∈ S, D.Denom (W E F) Y)
    (hxy : ∀ Y ∈ S, basisParams E F (basisLength (W E F) Y D.p D.j) = basisBox (𝕂 := 𝕂) x ×ˢ basisBox (𝕂 := 𝕂) y)
    (hlimit : ∀ Y ∈ S, ∀ t ∈ params x y, D.Limits Y t) :
    ∃ I A : (CrtIndex (𝕂 := 𝕂)) → (Polynomial 𝕂), (∀ i ∈ inputs x y S, D.ready E F i (I i) (A i)) ∧
      (∑ Y ∈ S, D.remSum Y (W E F)) =
        ∑ i ∈ inputs x y S, D.entry E F i (I i) (A i) := by
  choose! I A hv using (fun Y hY => raw_one hf hz hd he hw hmod (hy Y hY)
    (hc Y hY) (hxy Y hY) (hlimit Y hY))
  refine ⟨fun i => I i.2,fun i => A i.2,?_,?_⟩
  · intro i hi
    obtain ⟨ht,hY⟩ := mem_product.mp hi
    exact (hv _ hY).1 _ ht
  · rw [inputs,sum_product,sum_comm (s := params x y)]
    exact sum_congr rfl fun Y hY => (hv Y hY).2

end Frame
end
end Chowla06.Dual

namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

variable {n d e r k : ℕ} {D : Frame (𝕂 := 𝕂)} {Y Z E F : (Polynomial 𝕂)}

structure Height (D : Frame (𝕂 := 𝕂)) (n d e r k : ℕ) : Prop extends Layer D n d e r k where
  hj : D.j = resLength r (m n d e r) k
  hd : D.δ = boundDelta n d e r k
  hp : D.p.natDegree = r
  hmod : D.l % 3 ≠ D.w % 3
  freq : D.Freq

theorem sizes (H : Window n d e r) (hr : 100 ≤ r) (hk : k = r/1000) :
    let j := resLength r (m n d e r) k
    let δ := boundDelta n d e r k
    δ ≤ wideA n d e r ∧ δ + j < 2*(wideA n d e r + wideV d e r) ∧
      wideA n d e r ≤ n := by
  have hb := H.budget
  have ht := H.wide_total
  have hδ := (H.boundWindow_delta hr hk).2
  have he := H.witness.2.2.1
  dsimp only
  simp only [wideA,wideV,a,s,Window.v,Δ,m,resLength] at ⊢ he
  omega

namespace Height

omit [Fintype 𝕂] [DecidableEq 𝕂] [CharP 𝕂 3] in
theorem hz (H : Height D n d e r k) : D.z = wideA n d e r := by
  have := D.hzw
  have := H.hw
  omega

theorem param_limits (H : Height D n d e r k) (hy : D.RightBand r (wideV d e r) Y)
    (t : (Polynomial 𝕂) × (Polynomial 𝕂)) (ht : t ∈ Frame.params (coeffLen n d e r k D.l 0)
      (coeffLen n d e r k D.w 0)) : D.Limits Y t := by
  have h0 := (sizes H.wind H.hr H.hk).2.1
  have hs : D.δ+D.j < D.size Y := by
    rw [Frame.size,H.hz,hy.hd,H.hd,H.hj]
    omega
  have hm : D.size Y = 2*(wideA n d e r+wideV d e r)+(r+wideV d e r) := by
    rw [Frame.size,H.hz,D.hp.natDegree_mul hy.hm,H.hp,hy.hd]
  have hbox (x : (Polynomial 𝕂)) (l : ℕ) (hx : x ∈ basisBox (𝕂 := 𝕂) (coeffLen n d e r k l 0)) :
      x = 0 ∨ 3*x.natDegree+l+D.j < D.size Y := by
    by_cases h : x = 0
    · exact Or.inl h
    right
    have hz' := (natDegree_lt_iff_degree_lt h).mpr ((basisBox_mem _ _).mp hx)
    unfold coeffLen wideLen at hz'
    rw [H.hj,hm]
    omega
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_erase.mp ht).2
  exact ⟨hy.hm,hy.hp,hs,hbox _ _ h₁,hbox _ _ h₂⟩

theorem param_boxes (H : Height D n d e r k) (hz : Z.Monic) (hd : Z.natDegree = D.z)
    (he : E.natDegree = D.l) (hw : F.natDegree = D.w)
    (hy : D.RightBand r (wideV d e r) Y) :
    basisParams E F (basisLength Z Y D.p D.j) =
      basisBox (𝕂 := 𝕂) (coeffLen n d e r k D.l 0) ×ˢ basisBox (𝕂 := 𝕂) (coeffLen n d e r k D.w 0) := by
  rw [basisLength,D.hp.natDegree_mul hy.hm,hz.natDegree_mul hy.hm,
    H.hp,hy.hd,hd,H.hz,H.hj,basisParams,he,hw]
  rfl

theorem estimate (H : Height D n d e r k) (S T : Finset (Polynomial 𝕂))
    (hS : ∀ Z ∈ S, Z.Monic ∧ Z.natDegree = wideA n d e r ∧
      ∃ E F : (Polynomial 𝕂), W E F = Z ∧ E.natDegree = D.l ∧ F.natDegree = D.w)
    (hT : ∀ Y ∈ T, D.RightBand r (wideV d e r) Y)
    (hc : ∀ Z ∈ S, ∀ Y ∈ T, D.Denom Z Y) :
    (∑ Z ∈ S, ‖∑ Y ∈ T, D.remSum Y Z‖)*(Fintype.card 𝕂)^(2*r) ≤
      ((wideV d e r+1:ℕ):ℝ)*(Fintype.card 𝕂 : ℝ)^(wideA n d e r+wideV d e r+1) := by
  refine H.toLayer.aggregate (Frame.right_indices hT _ _)
    (fun Z hz => ⟨(hS Z hz).1.ne_zero,(hS Z hz).2.2⟩) (fun Z => ∑ Y ∈ T,D.remSum Y Z) ?_
  rintro _ hZ E F rfl he hw
  obtain ⟨hz,hd,_⟩ := hS _ hZ
  rw [← H.hz] at hd
  exact Frame.raw_many H.freq hz hd he hw H.hmod hT (hc _ hZ)
    (fun _ hy => H.param_boxes hz hd he hw (hT _ hy)) (fun _ hy => H.param_limits (hT _ hy))

end Height
end
end Chowla06.Dual

namespace Chowla06.Dual
open Chowla02 Polynomial Finset Chowla02.Window
open scoped Classical
noncomputable section

variable {n d e r k A : ℕ} {S T : Finset (Polynomial 𝕂)}

def HasHeight (A l w : ℕ) (Z : (Polynomial 𝕂)) : Prop :=
  l+w = A+1 ∧ l ≤ w ∧ l % 3 ≠ w % 3 ∧
    ∃ E F : (Polynomial 𝕂), W E F = Z ∧ E.natDegree = l ∧ F.natDegree = w

theorem find_height {Z : (Polynomial 𝕂)} (hm : Z.Monic) (hd : Z.natDegree = A)
    (hs : IsCoprime Z (derivative Z)) :
    ∃ l, HasHeight A l (A+1-l) Z := by
  obtain ⟨E,F,hw,hl,hmod⟩ := basisReduce hm.ne_zero (squarefree_W_exists _ hs)
  obtain ⟨he,hf⟩ := basis_ne hm.ne_zero hw
  have h := W_natDegree_add_one he hf hmod
  rw [hw,hd] at h
  refine ⟨E.natDegree,?_⟩
  rw [show A+1-E.natDegree = F.natDegree by omega]
  exact ⟨h.symm,hl,hmod,E,F,hw,rfl,rfl⟩

theorem sum_heights (hS : ∀ Z ∈ S, Z.Monic ∧ Z.natDegree = A ∧ IsCoprime Z (derivative Z))
    (f : (Polynomial 𝕂) → ℂ) {B c : ℝ} (hB : 0 ≤ B)
    (hu : ∀ l w, l+w = A+1 → l ≤ w → l % 3 ≠ w % 3 →
      ∀ V ⊆ S, (∀ Z ∈ V, ∃ E F : (Polynomial 𝕂), W E F = Z ∧ E.natDegree = l ∧ F.natDegree = w) →
      (∑ Z ∈ V, ‖f Z‖)*c ≤ B) :
    (∑ Z ∈ S, ‖f Z‖)*c ≤ ((A+2:ℕ):ℝ)*B := by
  choose! u h using (fun Z hz => find_height (hS Z hz).1 (hS Z hz).2.1 (hS Z hz).2.2)
  have hm (Z : (Polynomial 𝕂)) (hz : Z ∈ S) : u Z ∈ range (A+2) := by
    have := (h Z hz).1
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hm, sum_mul]
  refine (sum_le_card_nsmul _ _ B ?_).trans_eq (by rw [card_range,nsmul_eq_mul])
  intro l _
  rcases (S.filter fun Z => u Z = l).eq_empty_or_nonempty with he|⟨Z,hz⟩
  · rw [he,sum_empty,zero_mul]
    exact hB
  obtain ⟨hz',hl⟩ := mem_filter.mp hz
  have hs := h Z hz'
  rw [hl] at hs
  apply hu _ _ hs.1 hs.2.1 hs.2.2.1 _ (filter_subset _ _)
  intro Z hZ
  obtain ⟨hZ',heq⟩ := mem_filter.mp hZ
  have hh := h Z hZ'
  rw [heq] at hh
  exact hh.2.2.2

structure Scene (n d e r k : ℕ) where
  H : Window n d e r
  he : e ≤ d
  hr : 100 ≤ r
  hk : k = r/1000
  hs : 200*n ≤ r*r
  M : (Polynomial 𝕂)
  L : (Polynomial 𝕂)
  p : (Polynomial 𝕂)
  q : (Polynomial 𝕂)
  a : (Polynomial 𝕂)
  b : (Polynomial 𝕂)
  χ : AddChar (Polynomial.degreeLT 𝕂 (n-d-e)) ℂ
  hm : M.Monic
  hp : p.Monic
  hq : q.Monic
  dm : M.natDegree = e
  dp : p.natDegree = r
  dq : q.natDegree ≤ 6*k
  ha : a.natDegree ≤ n-d-e + M.natDegree
  hχ : ∀ x : Polynomial.degreeLT 𝕂 (n-d-e), (∃ v : (Polynomial 𝕂),
    v.degree < dualLength r (m n d e r) k ∧ x.val = q*v) → χ x = 1

namespace Scene
variable (s : Scene (𝕂 := 𝕂) n d e r k)

def frame {l w : ℕ} (h : l+w = wideA n d e r+1) : Frame (𝕂 := 𝕂) where
  N := n-d-e
  j := resLength r (m n d e r) k
  δ := boundDelta n d e r k
  l := l
  w := w
  z := wideA n d e r
  M := s.M
  L := s.L
  p := s.p
  q := s.q
  a := s.a
  b := s.b
  χ := s.χ
  hm := s.hm
  hp := s.hp
  hq := s.hq
  ha := s.ha
  hzw := h.symm
  hδ := (sizes s.H s.hr s.hk).1
  hN := by unfold boundDelta; omega

theorem isHeight {l w : ℕ} (h : l+w = wideA n d e r+1) (hl : l ≤ w)
    (hmod : l % 3 ≠ w % 3) : Height (s.frame h) n d e r k := by
  obtain ⟨_,hn,hj⟩ := resLength_window s.H s.hr s.hk s.dq
  refine ⟨⟨s.H,s.he,s.hr,s.hk,s.dq,s.hs,h,hl,?_⟩,rfl,rfl,s.dp,hmod,?_,hn,?_⟩
  · rw [(s.frame h).modulus_degree]
    dsimp only [frame,boundCost]
    rw [s.dp,s.dm]
  · exact s.dp.le.trans hj
  · exact resLength_annihilator s.hr s.hk s.dq s.χ s.hχ

def okRight (Y : (Polynomial 𝕂)) : Prop :=
  Y.Monic ∧ Y.natDegree = wideV d e r ∧ IsCoprime s.p Y ∧
  ∃ I : Finset (Polynomial 𝕂), Y = ∏ P ∈ I,P ∧
    ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧
      IsCoprime P ((s.p*(s.M*s.q^3))^2) ∧
      crtPhaseBase (s.q^3*s.p^2*s.L^2*s.M^2) (W (s.M*s.L*s.p) (s.M*s.b-s.L*s.a)) P ≠ 0

def okPair (Z Y : (Polynomial 𝕂)) : Prop :=
  IsCoprime (Z*Y) (derivative (Z*Y)) ∧ IsCoprime (Z*Y) s.M ∧
  IsCoprime Y s.L ∧ IsCoprime (Z*Y) (s.p*s.q) ∧ IsCoprime (s.M*s.q^3) s.p

theorem estimate (hS : ∀ Z ∈ S, Z.Monic ∧ Z.natDegree = wideA n d e r ∧
    IsCoprime Z (derivative Z)) (hT : ∀ Y ∈ T, s.okRight Y)
    (hc : ∀ Z ∈ S, ∀ Y ∈ T, s.okPair Z Y) :
    (∑ Z ∈ S, ‖∑ Y ∈ T, dualRemainder s.p s.M s.L s.a s.b (asMonic Z,asMonic Y) s.χ‖)*
        (Fintype.card 𝕂)^(2*r) ≤
      ((wideA n d e r+2:ℕ):ℝ) * (((wideV d e r+1:ℕ):ℝ)*(Fintype.card 𝕂 : ℝ)^(wideA n d e r+wideV d e r+1)) := by
  apply sum_heights hS _ (by positivity)
  intro l w h hl hmod V hv hex
  apply (s.isHeight h hl hmod).estimate V T
  · exact fun Z hz => ⟨(hS _ (hv hz)).1,(hS _ (hv hz)).2.1,hex Z hz⟩
  · intro Y hy
    obtain ⟨hm,hd,hp,hpr⟩ := hT Y hy
    exact ⟨hm,hd,hp,hpr⟩
  · intro Z hz Y hy
    obtain ⟨hs,hm,hl,hp,hq⟩ := hc Z (hv hz) Y hy
    exact ⟨hs,hm,hl,hp,hq⟩

end Scene
end
end Chowla06.Dual

end PureThree
