import Mathlib
import Conjectures.Goldbach.FfsumOdd.GlobalEstimate

section

namespace DswRoughEmpty

open Polynomial Finset

abbrev mkOddData3 (K : Type) [field : Field K] [ft : Fintype K] (p : ℕ) [CharP K p] (hp : 3 ≤ p) :
    OddCarrier.Data p where
  K := K
  field := field
  ft := ft
  odd := by
    have hp_prime : Nat.Prime p := CharP.char_is_prime K p
    obtain ⟨d, _, hd⟩ := FiniteField.card K p
    have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
    rw [hd]
    exact hp_odd.pow
  characteristic := ringChar.eq K p

end DswRoughEmpty

end

section

open OddCarrier Polynomial Finset
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswRoughEmpty

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pattern.Unmarked

def dswV (d : ℕ) : Finset Poly :=
  (Finset.univ : Finset (Fin d → 𝓚)).image
    (fun a => ∑ i : Fin d, Polynomial.C (a i) * (Polynomial.X : Poly) ^ i.val)

def dswM (d : ℕ) : Finset Poly :=
  (dswV d).image (fun x => (Polynomial.X : Poly) ^ d + x)

def dswUpto (d : ℕ) : Finset Poly :=
  (Finset.range (d + 1)).biUnion dswM

def dswRough (y : ℕ) (F : Poly) : Prop :=
  Squarefree F ∧ ∀ P ∈ dswUpto y, Irreducible P → ¬ P ∣ F

def dswMu (F : Poly) : ℂ :=
  (-1 : ℂ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card

def dswDensity (y : ℕ) (h : Poly) : ℝ :=
  ∏ P ∈ (dswUpto y).filter Irreducible,
    (1 - (if P ∣ h then 1 else 2 : ℝ) / (𝓺 : ℝ) ^ P.natDegree)

theorem dswV_eq_vectors (d : ℕ) : dswV d = vectors d := by
  ext f
  rw [dswV, mem_image, mem_vectors, degree_lt_iff_coeff_zero]
  constructor
  · rintro ⟨a, _, rfl⟩ m hm
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    refine sum_eq_zero fun i _ => ite_eq_right (by omega)
  · intro hdeg
    refine ⟨fun i => f.coeff i.val, mem_univ _, ?_⟩
    ext m
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm : m < d
    · rw [sum_eq_single ⟨m, hm⟩]
      · simp
      · intro i _ hne
        exact ite_eq_right (fun h => hne (Fin.ext h.symm))
      · intro hmem
        exact (hmem (mem_univ _)).elim
    · rw [hdeg m (by omega)]
      refine sum_eq_zero fun i _ => ite_eq_right (by omega)

theorem dswM_eq_monics (d : ℕ) : dswM d = monics d := by
  ext P
  rw [dswM, dswV_eq_vectors, mem_image, mem_monics]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact monicAt_add (monicAt_x d) (mem_vectors.mp hx)
  · intro hP
    refine ⟨P - X ^ d, mem_vectors.mpr (diff_degree hP (monicAt_x d)), ?_⟩
    abel

theorem dswUpto_filter_irred (y : ℕ) :
    (dswUpto y).filter Irreducible = primeSet y := by
  ext P
  simp only [dswUpto, dswM_eq_monics, mem_filter, mem_biUnion, mem_range,
    mem_monics, mem_primeSet]
  constructor
  · rintro ⟨⟨d, hd, hm, hdeg⟩, hirr⟩
    exact ⟨hm, hirr, by omega⟩
  · rintro ⟨hm, hirr, hdeg⟩
    exact ⟨⟨P.natDegree, by omega, hm, rfl⟩, hirr⟩

theorem dswDensity_eq_avoid (y : ℕ) (h : Poly) :
    dswDensity y h = avoid y h := by
  rw [dswDensity, dswUpto_filter_irred]
  rfl

theorem dswRough_iff (y : ℕ) (F : Poly) :
    dswRough y F ↔ Squarefree F ∧ OddGoldbach.rough y F := by
  unfold dswRough OddGoldbach.rough
  rw [← dswUpto_filter_irred]
  simp only [mem_filter, and_imp]

theorem oddMu_eq_dswMu {F : Poly} (hF : F ≠ 0) :
    ((OddGoldbach.μ F : ℝ) : ℂ) = if Squarefree F then dswMu F else 0 := by
  have hsq := UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hF
  unfold OddGoldbach.μ dswMu
  by_cases hs : Squarefree F
  · rw [ite_eq_left (hsq.mp hs), ite_eq_left hs]
    push_cast
    rfl
  · rw [ite_eq_right (mt hsq.mpr hs), ite_eq_right hs]
    push_cast
    rfl

theorem h_natDegree_le {n : ℕ} {a : 𝓚} {h : Poly}
    (hh_top : h - C (1 - a) * X ^ n ∈ vectors n) :
    h.natDegree ≤ n := by
  have h1 : (h - C (1 - a) * X ^ n).natDegree ≤ n := by
    by_cases hz : h - C (1 - a) * X ^ n = 0
    · rw [hz, natDegree_zero]
      exact Nat.zero_le n
    · have hd := mem_vectors.mp hh_top
      rw [degree_eq_natDegree hz] at hd
      have hlt : (h - C (1 - a) * X ^ n).natDegree < n := by exact_mod_cast hd
      omega
  have h2 : (C (1 - a) * (X : Poly) ^ n).natDegree ≤ n := natDegree_C_mul_X_pow_le (1 - a) n
  have heq : h = (h - C (1 - a) * X ^ n) + C (1 - a) * X ^ n := by abel
  rw [heq]
  exact (natDegree_add_le _ _).trans (max_le h1 h2)

theorem zero_mem_vectors (m : ℕ) : (0 : Poly) ∈ vectors m := by
  rw [mem_vectors, degree_zero]
  exact WithBot.bot_lt_coe m

theorem scale_mem_vectors {m : ℕ} (c : 𝓚) {x : Poly} (hx : x ∈ vectors m) :
    C c * x ∈ vectors m := by
  rw [C_mul']
  exact vector_scale hx c

theorem vectors_add {m : ℕ} {x y : Poly} (hx : x ∈ vectors m) (hy : y ∈ vectors m) :
    x + y ∈ vectors m := by
  rw [mem_vectors] at hx hy ⊢
  exact (degree_add_le x y).trans_lt (max_lt hx hy)

theorem vectors_neg {m : ℕ} {x : Poly} (hx : x ∈ vectors m) : -x ∈ vectors m := by
  rw [mem_vectors, degree_neg]
  exact mem_vectors.mp hx

theorem exists_frequency_of_addChar {m : ℕ} (ψ : Poly → ℂ)
    (hnorm : ∀ x ∈ vectors m, ‖ψ x‖ = 1)
    (hadd : ∀ x ∈ vectors m, ∀ z ∈ vectors m, ψ (x + z) = ψ x * ψ z) :
    ∃ f : Frequency, ∀ x ∈ vectors m, ψ x = phase f x := by
  have h0 : (0 : Poly) ∈ vectors m := zero_mem_vectors m
  have hinv := inversion ψ h0
  have hψ0 : ψ 0 ≠ 0 := by
    intro hz
    have hn := hnorm 0 h0
    rw [hz, norm_zero] at hn
    norm_num at hn
  have hex : ∃ f ∈ modes m, Critical.fourier m ψ f ≠ 0 := by
    by_contra! hall
    rw [wave, sum_eq_zero (fun f hf => by rw [hall f hf, zero_mul])] at hinv
    exact hψ0 hinv.symm
  obtain ⟨f, _, hf⟩ := hex
  have hS : (∑ x ∈ vectors m, ψ x * starRingEnd ℂ (phase f x)) ≠ 0 := by
    intro hz
    apply hf
    rw [Critical.fourier, hz, zero_div]
  refine ⟨f, fun z hz => ?_⟩
  have hshift :
      (∑ x ∈ vectors m, ψ (x + z) * starRingEnd ℂ (phase f (x + z))) =
        ∑ x ∈ vectors m, ψ x * starRingEnd ℂ (phase f x) :=
    sum_shift hz (fun x => ψ x * starRingEnd ℂ (phase f x))
  have hfactor :
      (∑ x ∈ vectors m, ψ (x + z) * starRingEnd ℂ (phase f (x + z))) =
        (ψ z * starRingEnd ℂ (phase f z)) *
          ∑ x ∈ vectors m, ψ x * starRingEnd ℂ (phase f x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [hadd x hx z hz, phase_add, map_mul]
    ring
  have hprod : ψ z * starRingEnd ℂ (phase f z) = 1 := by
    apply mul_right_cancel₀ hS
    rw [← hfactor, hshift, one_mul]
  have hconj : starRingEnd ℂ (phase f z) * phase f z = 1 := by
    rw [mul_comm, Complex.mul_conj', phase_norm, Complex.ofReal_one, one_pow]
  calc
    ψ z = (ψ z * starRingEnd ℂ (phase f z)) * phase f z := by
      rw [mul_assoc, hconj, mul_one]
    _ = phase f z := by rw [hprod, one_mul]

theorem isUnit_C_of_ne_zero {c : 𝓚} (hc : c ≠ 0) : IsUnit (C c) :=
  isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)

theorem associated_C_mul {c : 𝓚} (hc : c ≠ 0) (F : Poly) : Associated (C c * F) F :=
  associated_unit_mul_left F _ (isUnit_C_of_ne_zero hc)

theorem normalizedFactors_C_mul {c : 𝓚} (hc : c ≠ 0) (F : Poly) :
    UniqueFactorizationMonoid.normalizedFactors (C c * F) =
      UniqueFactorizationMonoid.normalizedFactors F :=
  (associated_C_mul hc F).normalizedFactors_eq

theorem factors_C_mul {c : 𝓚} (hc : c ≠ 0) (F : Poly) :
    OddGoldbach.factors (C c * F) = OddGoldbach.factors F := by
  unfold OddGoldbach.factors
  rw [normalizedFactors_C_mul hc F]

theorem mu_C_mul {c : 𝓚} (hc : c ≠ 0) (F : Poly) :
    OddGoldbach.μ (C c * F) = OddGoldbach.μ F := by
  unfold OddGoldbach.μ
  rw [normalizedFactors_C_mul hc F]

theorem rough_C_mul {y : ℕ} {c : 𝓚} (hc : c ≠ 0) {F : Poly} :
    OddGoldbach.rough y (C c * F) ↔ OddGoldbach.rough y F := by
  have hu := isUnit_C_of_ne_zero hc
  unfold OddGoldbach.rough
  refine forall₂_congr fun P _ => not_congr ?_
  exact hu.dvd_mul_left

theorem avoid_C_mul {c : 𝓚} (hc : c ≠ 0) (y : ℕ) (h : Poly) :
    OddGoldbach.avoid y (C c * h) = OddGoldbach.avoid y h := by
  have hu := isUnit_C_of_ne_zero hc
  unfold OddGoldbach.avoid
  refine prod_congr rfl fun P _ => ?_
  simp only [OddGoldbach.localWeight, hu.dvd_mul_left]

theorem avoid_neg (y : ℕ) (h : Poly) :
    OddGoldbach.avoid y (-h) = OddGoldbach.avoid y h := by
  unfold OddGoldbach.avoid
  refine prod_congr rfl fun P _ => ?_
  simp only [OddGoldbach.localWeight, dvd_neg]

theorem isCoprime_C_mul_right {c : 𝓚} (hc : c ≠ 0) {D F : Poly} :
    IsCoprime D (C c * F) ↔ IsCoprime D F := by
  constructor
  · intro h
    exact h.of_mul_right_right
  · rintro ⟨x, y, hxy⟩
    refine ⟨x, y * C c⁻¹, ?_⟩
    have h1 : C c⁻¹ * C c = (1 : Poly) := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
    linear_combination hxy + y * F * h1

theorem smoothAt_C_mul {c : 𝓚} (hc : c ≠ 0) {a : ℕ} {F : Poly} :
    smoothAt a (C c * F) ↔ smoothAt a F := by
  have hu := isUnit_C_of_ne_zero hc
  constructor
  · intro h P hm hi hd
    exact h P hm hi (hu.dvd_mul_left.mpr hd)
  · intro h P hm hi hd
    exact h P hm hi (hu.dvd_mul_left.mp hd)

theorem regularSample_C_mul {c : 𝓚} (hc : c ≠ 0) {D F : Poly} {a : ℕ} :
    regularSample D a (C c * F) ↔ regularSample D a F := by
  unfold regularSample
  rw [isCoprime_C_mul_right hc, smoothAt_C_mul hc]

theorem regularMarked_C_mul {c : 𝓚} (hc : c ≠ 0) {D F : Poly} {a U : ℕ} :
    regularMarked D a U (C c * F) ↔ regularMarked D a U F := by
  unfold regularMarked Cost.largeFactor
  rw [regularSample_C_mul hc, factors_C_mul hc]

theorem regular_C_mul {c : 𝓚} (hc : c ≠ 0) {D H : Poly} {a k : ℕ} :
    Regular D (C c * H) a k ↔ Regular D H a k := by
  have hne : C c ≠ 0 := C_ne_zero.mpr hc
  unfold Regular
  rw [mul_ne_zero_iff, and_iff_right hne, regularSample_C_mul hc, natDegree_C_mul hc]

theorem wronskian_C_mul (D F : Poly) (c : 𝓚) :
    OddGoldbach.wronskian D (C c * F) = C c * OddGoldbach.wronskian D F := by
  unfold OddGoldbach.wronskian Polynomial.wronskian
  rw [derivative_mul, derivative_C, zero_mul, zero_add]
  ring

theorem wronskian_add (D A B : Poly) :
    OddGoldbach.wronskian D (A + B) =
      OddGoldbach.wronskian D A + OddGoldbach.wronskian D B := by
  unfold OddGoldbach.wronskian Polynomial.wronskian
  rw [derivative_add]
  ring

theorem wronskian_natDegree_le {D A : Poly} {s d : ℕ}
    (hD : D.natDegree ≤ s) (hA : A.natDegree ≤ d) :
    (OddGoldbach.wronskian D A).natDegree ≤ d + s := by
  unfold OddGoldbach.wronskian Polynomial.wronskian
  have h1 : (D * derivative A).natDegree ≤ d + s := by
    refine natDegree_mul_le.trans ?_
    have hAp : (derivative A).natDegree ≤ d := (natDegree_derivative_le A).trans ((Nat.sub_le _ _).trans hA)
    omega
  have h2 : (derivative D * A).natDegree ≤ d + s := by
    refine natDegree_mul_le.trans ?_
    have hDp : (derivative D).natDegree ≤ s := (natDegree_derivative_le D).trans ((Nat.sub_le _ _).trans hD)
    omega
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

theorem exists_pth_root (a : 𝓚) : ∃ α : 𝓚, α ^ 𝓹 = a := by
  have hbij : Function.Bijective (fun t : 𝓚 => t ^ 𝓹) :=
    Finite.injective_iff_bijective.mp (frobenius_inj 𝓚 𝓹)
  exact hbij.2 a

theorem affine_monicAt {n : ℕ} {a : 𝓚} {h P : Poly}
    (hP : monicAt n P) (hh : h - C (1 - a) * X ^ n ∈ vectors n) :
    monicAt n (C a * P + h) := by
  have hx : P - X ^ n ∈ vectors n := mem_vectors.mpr (diff_degree hP (monicAt_x n))
  have hrem : C a * (P - X ^ n) + (h - C (1 - a) * X ^ n) ∈ vectors n :=
    vectors_add (scale_mem_vectors a hx) hh
  have heq : C a * P + h = X ^ n + (C a * (P - X ^ n) + (h - C (1 - a) * X ^ n)) := by
    rw [map_sub, map_one]
    ring
  rw [heq]
  exact monicAt_add (monicAt_x n) (mem_vectors.mp hrem)

theorem affine_eq_neg_scale {a : 𝓚} (ha : a ≠ 0) (h P : Poly) :
    C a * P + h = C (-a) * (-(C a⁻¹ * h) - P) := by
  have hmul : C (-a) * C a⁻¹ = (-1 : Poly) := by
    rw [← C_mul, neg_mul, mul_inv_cancel₀ ha, C_neg, C_1]
  symm
  calc
    C (-a) * (-(C a⁻¹ * h) - P) = -(C (-a) * C a⁻¹) * h - C (-a) * P := by ring
    _ = -(-1) * h - (-C a) * P := by rw [hmul, C_neg]
    _ = C a * P + h := by ring

theorem affine_eq_target {a : 𝓚} (ha : a ≠ 0) (h P : Poly) :
    -(C a⁻¹ * h) - P = C (-a⁻¹) * (C a * P + h) := by
  have hmul : C (-a⁻¹) * C a = (-1 : Poly) := by
    rw [← C_mul, neg_mul, inv_mul_cancel₀ ha, C_neg, C_1]
  symm
  calc
    C (-a⁻¹) * (C a * P + h) = (C (-a⁻¹) * C a) * P + C (-a⁻¹) * h := by ring
    _ = (-1) * P + (-C a⁻¹) * h := by rw [hmul, C_neg]
    _ = -(C a⁻¹ * h) - P := by ring

theorem prime_div_filter_card_le {P : Poly} (hP : P.Monic)
    (m y : ℕ) (hy : y + 1 ≤ P.natDegree) (X0 : Poly) :
    ((vectors m).filter fun x => P ∣ X0 + x).card ≤ 𝓺 ^ (m - min m (y + 1)) := by
  by_cases hdm : P.natDegree ≤ m
  · have hmin : min m (y + 1) = y + 1 := min_eq_right (by omega)
    rw [hmin]
    have h1 := Pick.affine_prime_miss hP (isCoprime_one_right (x := P)) hdm X0
    simp only [one_mul] at h1
    exact h1.trans (Nat.pow_le_pow_right order_pos (by omega))
  · have hcard1 : ((vectors m).filter fun x => P ∣ X0 + x).card ≤ 1 := by
      refine card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
      obtain ⟨hx₁m, hd₁⟩ := mem_filter.mp hx₁
      obtain ⟨hx₂m, hd₂⟩ := mem_filter.mp hx₂
      have hsub_mem : x₁ - x₂ ∈ vectors m := vector_sub hx₁m hx₂m
      have hdvd : P ∣ x₁ - x₂ := by
        rw [show x₁ - x₂ = (X0 + x₁) - (X0 + x₂) by ring]
        exact dvd_sub hd₁ hd₂
      by_contra hne
      have hsub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
      have hle := natDegree_le_of_dvd hdvd hsub_ne
      have hlt := short_degree hsub_mem hsub_ne
      omega
    exact hcard1.trans (Nat.one_le_pow _ _ order_pos)

theorem noncoprime_empty_card_le {h : Poly} {a : 𝓚} {n y : ℕ}
    (hh : h ≠ 0) (hh_deg : h.natDegree ≤ n) :
    ((vectors n).filter fun x =>
      let F := (X : Poly) ^ n + x
      let G := C a * F + h
      OddGoldbach.rough y F ∧ ¬ IsCoprime F G).card ≤
      n * 𝓺 ^ (n - min n (y + 1)) := by
  let S := (vectors n).filter fun x =>
    OddGoldbach.rough y ((X : Poly) ^ n + x) ∧
      ¬ IsCoprime ((X : Poly) ^ n + x) (C a * ((X : Poly) ^ n + x) + h)
  have hsub : S ⊆ (OddGoldbach.factors h).biUnion fun P =>
      (vectors n).filter fun x => y + 1 ≤ P.natDegree ∧ P ∣ (X : Poly) ^ n + x := by
    intro x hx
    obtain ⟨hxm, hrF, hnc⟩ := mem_filter.mp hx
    have hnotrel : ¬ IsRelPrime ((X : Poly) ^ n + x) (C a * ((X : Poly) ^ n + x) + h) :=
      fun hrel => hnc hrel.isCoprime
    unfold IsRelPrime at hnotrel
    push Not at hnotrel
    obtain ⟨d, hdF, hdG, hdnu⟩ := hnotrel
    have hhd : d ∣ h := by
      have hlin : h = (C a * ((X : Poly) ^ n + x) + h) - C a * ((X : Poly) ^ n + x) := by ring
      rw [hlin]
      exact dvd_sub hdG (dvd_mul_of_dvd_right hdF (C a))
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hh (zero_dvd_iff.mp hhd)
    obtain ⟨P, hPirr, hPd⟩ := WfDvdMonoid.exists_irreducible_factor hdnu hd0
    let Pm := normalize P
    have hPm_monic : Pm.Monic := monic_normalize hPirr.ne_zero
    have hPm_irr : Irreducible Pm := (normalize_associated P).symm.irreducible hPirr
    have hPm_F : Pm ∣ (X : Poly) ^ n + x := (normalize_associated P).dvd.trans (hPd.trans hdF)
    have hPm_h : Pm ∣ h := (normalize_associated P).dvd.trans (hPd.trans hhd)
    have hyP : y + 1 ≤ Pm.natDegree := by
      by_contra hle
      exact hrF Pm (mem_primeSet.mpr ⟨hPm_monic, hPm_irr, by omega⟩) hPm_F
    exact mem_biUnion.mpr ⟨Pm, (mem_factors hh).mpr ⟨hPm_monic, hPm_irr, hPm_h⟩,
      mem_filter.mpr ⟨hxm, hyP, hPm_F⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ => 𝓺 ^ (n - min n (y + 1))) ?_).trans ?_
  · intro P hP
    obtain ⟨hPm, _, _⟩ := (mem_factors hh).mp hP
    by_cases hyP : y + 1 ≤ P.natDegree
    · have hfeq : ((vectors n).filter fun x => y + 1 ≤ P.natDegree ∧ P ∣ (X : Poly) ^ n + x) =
          (vectors n).filter fun x => P ∣ (X : Poly) ^ n + x := by
        ext x
        simp [hyP]
      rw [hfeq]
      exact prime_div_filter_card_le hPm n y hyP ((X : Poly) ^ n)
    · have hfeq : ((vectors n).filter fun x => y + 1 ≤ P.natDegree ∧ P ∣ (X : Poly) ^ n + x) = ∅ := by
        ext x
        simp [hyP]
      rw [hfeq, card_empty]
      exact Nat.zero_le _
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _
      (((Multiset.toFinset_card_le _).trans (factors_size hh)).trans hh_deg)

theorem empty_sum_le_twisted {n y : ℕ} {a : 𝓚} (ha : a ≠ 0)
    {h : Poly} (hh : h ≠ 0) (hh_top : h - C (1 - a) * X ^ n ∈ vectors n)
    (χ : Poly → ℂ) (hχ1 : ∀ x ∈ vectors n, ‖χ x‖ = 1) :
    let F_t := -(C a⁻¹ * h)
    ‖∑ x ∈ dswV n,
      let F := (X : Poly) ^ n + x
      let G := C a * F + h
      if dswRough y (F * G) then dswMu F * dswMu G * χ x else 0‖ ≤
    ‖∑ P ∈ kept F_t y (monics n), (Pattern.Unmarked.duoSign F_t P : ℂ) * χ (P - X ^ n)‖ +
      (n : ℝ) * (𝓺 : ℝ) ^ (n - min n (y + 1)) := by
  intro F_t
  rw [dswV_eq_vectors]
  let g₁ : Poly → ℂ := fun x =>
    let F := (X : Poly) ^ n + x
    let G := C a * F + h
    if dswRough y (F * G) then dswMu F * dswMu G * χ x else 0
  let g₂ : Poly → ℂ := fun x =>
    let F := (X : Poly) ^ n + x
    let G := C a * F + h
    if Squarefree F ∧ Squarefree G ∧ OddGoldbach.rough y F ∧ OddGoldbach.rough y G
    then dswMu F * dswMu G * χ x else 0
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  have hbij : ∑ x ∈ vectors n, g₂ x =
      ∑ P ∈ kept F_t y (monics n), (Pattern.Unmarked.duoSign F_t P : ℂ) * χ (P - X ^ n) := by
    rw [kept, sum_filter]
    refine sum_bij (fun x _ => (X : Poly) ^ n + x)
      (fun x hx => mem_monics.mpr (monicAt_add (monicAt_x n) (mem_vectors.mp hx)))
      (fun x₁ _ x₂ _ he => add_left_cancel he)
      (fun P hP => ⟨P - X ^ n, mem_vectors.mpr (diff_degree (mem_monics.mp hP) (monicAt_x n)), by abel⟩)
      (fun x hx => ?_)
    dsimp only [g₂]
    let F := (X : Poly) ^ n + x
    let G := C a * F + h
    have hF_monic : monicAt n F := monicAt_add (monicAt_x n) (mem_vectors.mp hx)
    have hG_monic : monicAt n G := affine_monicAt hF_monic hh_top
    have hG_eq : G = C (-a) * (F_t - F) := affine_eq_neg_scale ha h F
    have hrough_G : OddGoldbach.rough y G ↔ OddGoldbach.rough y (F_t - F) := by
      rw [hG_eq]
      exact rough_C_mul hna
    have hmu_F : ((OddGoldbach.μ F : ℝ) : ℂ) = if Squarefree F then dswMu F else 0 :=
      oddMu_eq_dswMu hF_monic.1.ne_zero
    have hmu_G : ((OddGoldbach.μ (F_t - F) : ℝ) : ℂ) = if Squarefree G then dswMu G else 0 := by
      rw [← mu_C_mul hna (F_t - F), ← hG_eq]
      exact oddMu_eq_dswMu hG_monic.1.ne_zero
    have hsub_x : F - (X : Poly) ^ n = x := by dsimp only [F]; abel
    rw [hsub_x, Pattern.Unmarked.duoSign, Complex.ofReal_mul, hmu_F, hmu_G, ← hrough_G]
    change (if Squarefree F ∧ Squarefree G ∧ OddGoldbach.rough y F ∧ OddGoldbach.rough y G
      then dswMu F * dswMu G * χ x else 0) = _
    by_cases hr : OddGoldbach.rough y F ∧ OddGoldbach.rough y G
    · rw [ite_eq_left hr]
      by_cases hsF : Squarefree F <;> by_cases hsG : Squarefree G <;>
        simp [hsF, hsG, hr]
    · have hnot : ¬ (Squarefree F ∧ Squarefree G ∧ OddGoldbach.rough y F ∧ OddGoldbach.rough y G) :=
        fun h0 => hr h0.2.2
      rw [ite_eq_right hnot, ite_eq_right hr]
  have hdiff : ‖∑ x ∈ vectors n, g₁ x - ∑ x ∈ vectors n, g₂ x‖ ≤
      (n : ℝ) * (𝓺 : ℝ) ^ (n - min n (y + 1)) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hpt (x : Poly) (hx : x ∈ vectors n) :
        ‖g₁ x - g₂ x‖ ≤
          if OddGoldbach.rough y ((X : Poly) ^ n + x) ∧
            ¬ IsCoprime ((X : Poly) ^ n + x) (C a * ((X : Poly) ^ n + x) + h)
          then (1 : ℝ) else 0 := by
      let F := (X : Poly) ^ n + x
      let G := C a * F + h
      dsimp only [g₁, g₂]
      rw [dswRough_iff, squarefree_mul_iff]
      have hrel_iff : IsRelPrime F G ↔ IsCoprime F G :=
        ⟨fun h => h.isCoprime, fun h => h.isRelPrime⟩
      have hrough_mul : OddGoldbach.rough y (F * G) ↔
          OddGoldbach.rough y F ∧ OddGoldbach.rough y G := rough_mul
      rw [hrel_iff, hrough_mul]
      by_cases hc : IsCoprime F G
      · by_cases hcond : Squarefree F ∧ Squarefree G ∧ OddGoldbach.rough y F ∧ OddGoldbach.rough y G
        · have hcond1 : (IsCoprime F G ∧ Squarefree F ∧ Squarefree G) ∧
              OddGoldbach.rough y F ∧ OddGoldbach.rough y G := ⟨⟨hc, hcond.1, hcond.2.1⟩, hcond.2.2⟩
          rw [ite_eq_left hcond1, ite_eq_left hcond, sub_self, norm_zero]
          split_ifs <;> norm_num
        · have hcond1 : ¬ ((IsCoprime F G ∧ Squarefree F ∧ Squarefree G) ∧
              OddGoldbach.rough y F ∧ OddGoldbach.rough y G) :=
            fun h1 => hcond ⟨h1.1.2.1, h1.1.2.2, h1.2⟩
          rw [ite_eq_right hcond1, ite_eq_right hcond, sub_self, norm_zero]
          split_ifs <;> norm_num
      · have hcond1 : ¬ ((IsCoprime F G ∧ Squarefree F ∧ Squarefree G) ∧
            OddGoldbach.rough y F ∧ OddGoldbach.rough y G) := fun h1 => hc h1.1.1
        rw [ite_eq_right hcond1, zero_sub, norm_neg]
        by_cases hcond : Squarefree F ∧ Squarefree G ∧ OddGoldbach.rough y F ∧ OddGoldbach.rough y G
        · rw [ite_eq_left hcond]
          have hbad : OddGoldbach.rough y F ∧ ¬ IsCoprime F G := ⟨hcond.2.2.1, hc⟩
          rw [ite_eq_left hbad, norm_mul, norm_mul, hχ1 x hx, mul_one]
          have hmu1 (Z : Poly) : ‖dswMu Z‖ = 1 := by
            unfold dswMu
            rw [norm_pow, norm_neg, norm_one, one_pow]
          rw [hmu1 F, hmu1 G, mul_one]
        · rw [ite_eq_right hcond, norm_zero]
          split_ifs <;> norm_num
    refine (sum_le_sum hpt).trans ?_
    rw [sum_boole]
    exact_mod_cast noncoprime_empty_card_le hh (h_natDegree_le hh_top)
  have htri : ‖∑ x ∈ vectors n, g₁ x‖ ≤
      ‖∑ x ∈ vectors n, g₂ x‖ + ‖∑ x ∈ vectors n, g₁ x - ∑ x ∈ vectors n, g₂ x‖ := by
    simpa only [add_sub_cancel] using
      norm_add_le (∑ x ∈ vectors n, g₂ x) (∑ x ∈ vectors n, g₁ x - ∑ x ∈ vectors n, g₂ x)
  change ‖∑ x ∈ vectors n, g₁ x‖ ≤ _
  rw [← hbij]
  linarith [htri, hdiff]

end
end DswRoughEmpty

end
