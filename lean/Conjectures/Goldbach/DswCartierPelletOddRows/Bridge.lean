import Mathlib
import Conjectures.Goldbach.FfsumOdd.WideRow

section

namespace DswCartierPellet

open Polynomial Finset

abbrev mkOddData (K : Type) [field : Field K] [ft : Fintype K] (p : ℕ) [CharP K p] (hp : 5 ≤ p) :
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

end DswCartierPellet

end

section

open OddCarrier Polynomial Finset
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswCartierPellet

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick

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

def weightOf (a : 𝓚) (b : Poly → Poly → ℂ) (J X : Poly) : ℂ :=
  if Squarefree (C (-a⁻¹) * X) then b (C (-a⁻¹) * X) J else 0

theorem weightOf_norm_le (a : 𝓚) (b : Poly → Poly → ℂ)
    (hb : ∀ A J, ‖b A J‖ ≤ 1) (J X : Poly) :
    ‖weightOf a b J X‖ ≤ 1 := by
  unfold weightOf
  split_ifs
  · exact hb _ _
  · simp

theorem scale_mem_vectors {m : ℕ} (c : 𝓚) {x : Poly} (hx : x ∈ vectors m) :
    C c * x ∈ vectors m := by
  rw [C_mul']
  exact vector_scale hx c

theorem prime_div_filter_card_le {P V : Poly} (hP : P.Monic) (hc : IsCoprime P V)
    (m y : ℕ) (hy : y + 1 ≤ P.natDegree) (X : Poly) :
    ((vectors m).filter fun x => P ∣ X + V * x).card ≤ 𝓺 ^ (m - min m (y + 1)) := by
  by_cases hdm : P.natDegree ≤ m
  · have hmin : min m (y + 1) = y + 1 := min_eq_right (by omega)
    rw [hmin]
    exact (affine_prime_miss hP hc hdm X).trans
      (Nat.pow_le_pow_right order_pos (by omega))
  · have hmin : min m (y + 1) ≤ m := min_le_left _ _
    have hcard1 : ((vectors m).filter fun x => P ∣ X + V * x).card ≤ 1 := by
      refine card_le_one.mpr fun x₁ hx₁ x₂ hx₂ => ?_
      obtain ⟨hx₁m, hd₁⟩ := mem_filter.mp hx₁
      obtain ⟨hx₂m, hd₂⟩ := mem_filter.mp hx₂
      have hsub_mem : x₁ - x₂ ∈ vectors m := vector_sub hx₁m hx₂m
      have hdvd : P ∣ x₁ - x₂ := by
        apply hc.dvd_of_dvd_mul_left
        rw [show V * (x₁ - x₂) = (X + V * x₁) - (X + V * x₂) by ring]
        exact dvd_sub hd₁ hd₂
      by_contra hne
      have hsub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
      have hle := natDegree_le_of_dvd hdvd hsub_ne
      have hlt := short_degree hsub_mem hsub_ne
      omega
    exact hcard1.trans (Nat.one_le_pow _ _ order_pos)

theorem noncoprime_rough_card_le {h E J A₀ C₀ : Poly} {a : 𝓚} {m y n : ℕ}
    (hh : h ≠ 0) (hh_deg : h.natDegree ≤ n) (hcopJ : IsCoprime J h)
    (heq : J * C₀ = C a * E * A₀ + h) :
    ((vectors m).filter fun x =>
      let A := A₀ + J * x
      let C_val := C₀ + C a * E * x
      OddGoldbach.rough y A ∧ ¬ IsCoprime A C_val).card ≤
      n * 𝓺 ^ (m - min m (y + 1)) := by
  let S := (vectors m).filter fun x =>
    OddGoldbach.rough y (A₀ + J * x) ∧ ¬ IsCoprime (A₀ + J * x) (C₀ + C a * E * x)
  have hsub : S ⊆ (factors h).biUnion fun P =>
      (vectors m).filter fun x => y + 1 ≤ P.natDegree ∧ P ∣ A₀ + J * x := by
    intro x hx
    obtain ⟨hxm, hrA, hnc⟩ := mem_filter.mp hx
    have hnotrel : ¬ IsRelPrime (A₀ + J * x) (C₀ + C a * E * x) :=
      fun hrel => hnc hrel.isCoprime
    unfold IsRelPrime at hnotrel
    push Not at hnotrel
    obtain ⟨d, hdA, hdC, hdnu⟩ := hnotrel
    have hhd : d ∣ h := by
      have hlin : h = J * (C₀ + C a * E * x) - C a * E * (A₀ + J * x) := by
        linear_combination -heq
      rw [hlin]
      exact dvd_sub (dvd_mul_of_dvd_right hdC J) (dvd_mul_of_dvd_right hdA (C a * E))
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hh (zero_dvd_iff.mp hhd)
    obtain ⟨P, hPirr, hPd⟩ := WfDvdMonoid.exists_irreducible_factor hdnu hd0
    let Pm := normalize P
    have hPm_monic : Pm.Monic := monic_normalize hPirr.ne_zero
    have hPm_irr : Irreducible Pm := (normalize_associated P).symm.irreducible hPirr
    have hPm_A : Pm ∣ A₀ + J * x := (normalize_associated P).dvd.trans (hPd.trans hdA)
    have hPm_h : Pm ∣ h := (normalize_associated P).dvd.trans (hPd.trans hhd)
    have hyP : y + 1 ≤ Pm.natDegree := by
      by_contra hle
      exact hrA Pm (mem_primeSet.mpr ⟨hPm_monic, hPm_irr, by omega⟩) hPm_A
    exact mem_biUnion.mpr ⟨Pm, (mem_factors hh).mpr ⟨hPm_monic, hPm_irr, hPm_h⟩,
      mem_filter.mpr ⟨hxm, hyP, hPm_A⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ => 𝓺 ^ (m - min m (y + 1))) ?_).trans ?_
  · intro P hP
    obtain ⟨hPm, _, hPh⟩ := (mem_factors hh).mp hP
    by_cases hyP : y + 1 ≤ P.natDegree
    · have hfeq : ((vectors m).filter fun x => y + 1 ≤ P.natDegree ∧ P ∣ A₀ + J * x) =
          (vectors m).filter fun x => P ∣ A₀ + J * x := by
        ext x
        simp [hyP]
      rw [hfeq]
      exact prime_div_filter_card_le hPm (hcopJ.symm.of_isCoprime_of_dvd_left hPh) m y hyP A₀
    · have hfeq : ((vectors m).filter fun x => y + 1 ≤ P.natDegree ∧ P ∣ A₀ + J * x) = ∅ := by
        ext x
        simp [hyP]
      rw [hfeq, card_empty]
      exact Nat.zero_le _
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _
      (((Multiset.toFinset_card_le _).trans (factors_size hh)).trans hh_deg)

theorem rough_C_mul {y : ℕ} {c : 𝓚} (hc : c ≠ 0) {F : Poly} :
    OddGoldbach.rough y (C c * F) ↔ OddGoldbach.rough y F := by
  have hu : IsUnit (C c) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  unfold OddGoldbach.rough
  refine forall₂_congr fun P _ => not_congr ?_
  exact hu.dvd_mul_left

theorem rough_unit_factor {y : ℕ} {U F : Poly} (hU : OddGoldbach.rough y U) :
    OddGoldbach.rough y (U * F) ↔ OddGoldbach.rough y F := by
  constructor
  · intro h P hP hd
    exact h P hP (dvd_mul_of_dvd_right hd U)
  · exact fun h => hU.mul h

theorem row_sum_le_realRow {n u v m y : ℕ} {a : 𝓚} (ha : a ≠ 0)
    {h E J A₀ C₀ : Poly} (hh : h ≠ 0) (hh_deg : h.natDegree ≤ n)
    (hE : monicAt v E) (_hJ : monicAt u J)
    (hrE : OddGoldbach.rough y E) (hrJ : OddGoldbach.rough y J)
    (hcopJ : IsCoprime J h)
    (hC₀ : monicAt (n - u) C₀) (hvm : v + m ≤ n - u)
    (heq : J * C₀ = C a * E * A₀ + h)
    (b : Poly → Poly → ℂ) (hb : ∀ A J, ‖b A J‖ ≤ 1)
    (χ : Poly → ℂ) (hχ1 : ∀ x ∈ vectors m, ‖χ x‖ = 1)
    (hχ2 : ∀ x ∈ vectors m, ∀ z ∈ vectors m, χ (x + z) = χ x * χ z) :
    ∃ f : Frequency,
      ‖∑ x ∈ vectors m,
        let A := A₀ + J * x
        let C_val := C₀ + C a * E * x
        if dswRough y (A * C_val) then b A J * dswMu C_val * χ x else 0‖ ≤
      realRow E J h (C (-a) * A₀) C₀ m y (weightOf a b J) f +
        (n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1)) := by
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  have hna_inv : -a⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero ha)
  let ψ : Poly → ℂ := fun x' => χ (C (-a⁻¹) * x')
  have hψ1 : ∀ x' ∈ vectors m, ‖ψ x'‖ = 1 :=
    fun x' hx' => hχ1 _ (scale_mem_vectors (-a⁻¹) hx')
  have hψ2 : ∀ x' ∈ vectors m, ∀ z' ∈ vectors m, ψ (x' + z') = ψ x' * ψ z' := by
    intro x' hx' z' hz'
    dsimp only [ψ]
    rw [mul_add]
    exact hχ2 _ (scale_mem_vectors (-a⁻¹) hx') _ (scale_mem_vectors (-a⁻¹) hz')
  obtain ⟨f, hf⟩ := exists_frequency_of_addChar ψ hψ1 hψ2
  refine ⟨f, ?_⟩
  let g₁ : Poly → ℂ := fun x =>
    let A := A₀ + J * x
    let C_val := C₀ + C a * E * x
    if dswRough y (A * C_val) then b A J * dswMu C_val * χ x else 0
  let g₂ : Poly → ℂ := fun x =>
    let A := A₀ + J * x
    let C_val := C₀ + C a * E * x
    if Squarefree A ∧ Squarefree C_val ∧ OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
    then b A J * dswMu C_val * χ x else 0
  have hbij : ∑ x ∈ vectors m, g₂ x =
      correlation m (fun x' =>
        (Trunc.pass y h (E * (C (-a) * A₀) + E * J * x') : ℂ) *
          Pick.rowSign E J (C (-a) * A₀) C₀ (weightOf a b J) x') f := by
    refine sum_bij (fun x _ => C (-a) * x)
      (fun x hx => scale_mem_vectors (-a) hx)
      (fun x₁ _ x₂ _ he => ?_)
      (fun x' hx' => ⟨C (-a⁻¹) * x', scale_mem_vectors (-a⁻¹) hx', ?_⟩)
      (fun x hx => ?_)
    · exact mul_left_cancel₀ (C_ne_zero.mpr hna) he
    · rw [← mul_assoc, ← C_mul, neg_mul_neg, mul_inv_cancel₀ ha, C_1, one_mul]
    · have hx_inv : C (-a⁻¹) * (C (-a) * x) = x := by
        rw [← mul_assoc, ← C_mul, neg_mul_neg, inv_mul_cancel₀ ha, C_1, one_mul]
      have hphase : phase f (C (-a) * x) = χ x := by
        have hfx := hf (C (-a) * x) (scale_mem_vectors (-a) hx)
        dsimp only [ψ] at hfx
        rw [hx_inv] at hfx
        exact hfx.symm
      dsimp only
      rw [hphase]
      let A := A₀ + J * x
      let C_val := C₀ + C a * E * x
      have hC_eq : C₀ - E * (C (-a) * x) = C_val := by
        dsimp only [C_val]
        rw [C_neg]
        ring
      have hC_monic : monicAt (n - u) C_val := by
        rw [← hC_eq]
        exact row_move hE hC₀ hvm (scale_mem_vectors (-a) hx)
      have hX_eq : C (-a⁻¹) * (C (-a) * A₀ + J * (C (-a) * x)) = A := by
        have hfactor : C (-a) * A₀ + J * (C (-a) * x) = C (-a) * A := by
          dsimp only [A]
          ring
        rw [hfactor, ← mul_assoc, ← C_mul, neg_mul_neg, inv_mul_cancel₀ ha, C_1, one_mul]
      have hY_eq : E * (C (-a) * A₀) + E * J * (C (-a) * x) = C (-a) * (E * A) := by
        dsimp only [A]
        ring
      have hF_sub : h - (E * (C (-a) * A₀) + E * J * (C (-a) * x)) = J * C_val := by
        dsimp only [A, C_val]
        rw [C_neg]
        linear_combination -heq
      have hpass : (Trunc.pass y h (E * (C (-a) * A₀) + E * J * (C (-a) * x)) : ℂ) =
          if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val then 1 else 0 := by
        unfold Trunc.pass
        rw [hF_sub, hY_eq, rough_C_mul hna, rough_unit_factor hrE, rough_unit_factor hrJ]
        split_ifs <;> simp
      have hsign : Pick.rowSign E J (C (-a) * A₀) C₀ (weightOf a b J) (C (-a) * x) =
          if Squarefree A ∧ Squarefree C_val then b A J * dswMu C_val else 0 := by
        unfold Pick.rowSign weightOf
        rw [hX_eq, hC_eq, oddMu_eq_dswMu hC_monic.1.ne_zero]
        by_cases hsA : Squarefree A <;> by_cases hsC : Squarefree C_val <;> simp [hsA, hsC]
      rw [hpass, hsign]
      change (if Squarefree A ∧ Squarefree C_val ∧ OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
        then b A J * dswMu C_val * χ x else 0) = _
      by_cases hs : Squarefree A ∧ Squarefree C_val <;>
        by_cases hr : OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
      · rw [ite_eq_left ⟨hs.1, hs.2, hr⟩, ite_eq_left hr, ite_eq_left hs]; ring
      · have hnot : ¬ (Squarefree A ∧ Squarefree C_val ∧ OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val) :=
          fun h0 => hr h0.2.2
        rw [ite_eq_right hnot, ite_eq_right hr]; ring
      · have hnot : ¬ (Squarefree A ∧ Squarefree C_val ∧ OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val) :=
          fun h0 => hs ⟨h0.1, h0.2.1⟩
        rw [ite_eq_right hnot, ite_eq_right hs]; ring
      · have hnot : ¬ (Squarefree A ∧ Squarefree C_val ∧ OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val) :=
          fun h0 => hs ⟨h0.1, h0.2.1⟩
        rw [ite_eq_right hnot, ite_eq_right hs]; ring
  have hdiff : ‖∑ x ∈ vectors m, g₁ x - ∑ x ∈ vectors m, g₂ x‖ ≤
      (n : ℝ) * (𝓺 : ℝ) ^ (m - min m (y + 1)) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hpt (x : Poly) (hx : x ∈ vectors m) :
        ‖g₁ x - g₂ x‖ ≤
          if OddGoldbach.rough y (A₀ + J * x) ∧
            ¬ IsCoprime (A₀ + J * x) (C₀ + C a * E * x) then (1 : ℝ) else 0 := by
      let A := A₀ + J * x
      let C_val := C₀ + C a * E * x
      dsimp only [g₁, g₂]
      rw [dswRough_iff, squarefree_mul_iff]
      have hrel_iff : IsRelPrime A C_val ↔ IsCoprime A C_val :=
        ⟨fun h => h.isCoprime, fun h => h.isRelPrime⟩
      have hrough_mul : OddGoldbach.rough y (A * C_val) ↔
          OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val :=
        ⟨fun h => ⟨fun P hP hd => h P hP (dvd_mul_of_dvd_left hd _),
          fun P hP hd => h P hP (dvd_mul_of_dvd_right hd _)⟩,
          fun ⟨h1, h2⟩ => h1.mul h2⟩
      rw [hrel_iff, hrough_mul]
      by_cases hc : IsCoprime A C_val
      · by_cases hcond : Squarefree A ∧ Squarefree C_val ∧ OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
        · have hcond1 : (IsCoprime A C_val ∧ Squarefree A ∧ Squarefree C_val) ∧
              OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val := ⟨⟨hc, hcond.1, hcond.2.1⟩, hcond.2.2⟩
          rw [ite_eq_left hcond1, ite_eq_left hcond, sub_self, norm_zero]
          split_ifs <;> norm_num
        · have hcond1 : ¬ ((IsCoprime A C_val ∧ Squarefree A ∧ Squarefree C_val) ∧
              OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val) :=
            fun h1 => hcond ⟨h1.1.2.1, h1.1.2.2, h1.2⟩
          rw [ite_eq_right hcond1, ite_eq_right hcond, sub_self, norm_zero]
          split_ifs <;> norm_num
      · have hcond1 : ¬ ((IsCoprime A C_val ∧ Squarefree A ∧ Squarefree C_val) ∧
            OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val) := fun h1 => hc h1.1.1
        rw [ite_eq_right hcond1, zero_sub, norm_neg]
        by_cases hcond : Squarefree A ∧ Squarefree C_val ∧ OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
        · rw [ite_eq_left hcond]
          have hbad : OddGoldbach.rough y A ∧ ¬ IsCoprime A C_val := ⟨hcond.2.2.1, hc⟩
          rw [ite_eq_left hbad, norm_mul, norm_mul, hχ1 x hx, mul_one]
          have hmu1 : ‖dswMu C_val‖ = 1 := by
            unfold dswMu
            rw [norm_pow, norm_neg, norm_one, one_pow]
          rw [hmu1, mul_one]
          exact hb A J
        · rw [ite_eq_right hcond, norm_zero]
          split_ifs <;> norm_num
    refine (sum_le_sum hpt).trans ?_
    rw [sum_boole]
    exact_mod_cast noncoprime_rough_card_le hh hh_deg hcopJ heq
  have htri : ‖∑ x ∈ vectors m, g₁ x‖ ≤
      ‖∑ x ∈ vectors m, g₂ x‖ + ‖∑ x ∈ vectors m, g₁ x - ∑ x ∈ vectors m, g₂ x‖ := by
    simpa only [add_sub_cancel] using
      norm_add_le (∑ x ∈ vectors m, g₂ x) (∑ x ∈ vectors m, g₁ x - ∑ x ∈ vectors m, g₂ x)
  have hnorm_eq : ‖∑ x ∈ vectors m, g₂ x‖ =
      realRow E J h (C (-a) * A₀) C₀ m y (weightOf a b J) f := by
    rw [hbij]
    rfl
  linarith [htri, hnorm_eq, hdiff]

end
end DswCartierPellet

end
