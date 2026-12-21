import Mathlib
import Conjectures.Goldbach.DswCartierPelletOddRows.Bridge
import Conjectures.Goldbach.FfsumOdd.SliceTail

section

namespace DswLeastPrime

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

end DswLeastPrime

end

section

open OddCarrier Polynomial Finset
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswLeastPrime

noncomputable section

open OddGoldbach OddGoldbach.Critical DswCartierPellet
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul normalizedFactors_irreducible squarefree_iff_nodup_normalizedFactors)

def dswG (a : 𝓚) (h F : Poly) : Poly := C a * F + h

def degType (F : Poly) : Multiset ℕ :=
  (normalizedFactors F).map Polynomial.natDegree

def degRange (l r : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun u' => l * (n : ℝ) ≤ (u' : ℝ) ∧ (u' : ℝ) ≤ r * (n : ℝ)

def primeDegRange (d : ℝ) (y n : ℕ) : Finset ℕ :=
  (Finset.Ioo y n).filter fun v => (v : ℝ) < d * (n : ℝ)

def shareW (d : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) (v : ℕ) (X : Poly) : ℝ :=
  if Squarefree X then
    f (v ::ₘ degType X) /
      (((factors X).filter fun P => (P.natDegree : ℝ) < d * (n : ℝ)).card + 1 : ℝ)
  else 0

def Z_real (l r : ℝ) (n : ℕ) (G : Poly) : ℝ :=
  ∑ D ∈ (dswUpto n).filter (fun D => D ∣ G ∧ l * (n : ℝ) ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ r * (n : ℝ)),
    (if 2 * D.natDegree = n then (1 / 2 : ℝ) else 1) *
      ((-1 : ℝ) ^ (normalizedFactors (G / D)).card)

def targetRealSum (d u U : ℝ) (y n : ℕ) (a : 𝓚) (h : Poly) (f : Multiset ℕ → ℝ) : ℝ :=
  ∑ F ∈ monics n,
    let G := dswG a h F
    if dswRough y (F * G) ∧ (∃ j ∈ degType F, (j : ℝ) < d * (n : ℝ))
    then f (degType F) * Z_real u U n G else 0

def relaxedCell (d : ℝ) (y n : ℕ) (a : 𝓚) (h : Poly) (f : Multiset ℕ → ℝ) (v u' : ℕ) : ℝ :=
  ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
    ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
      if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
      then shareW d n f v X * OddGoldbach.μ Y else 0

theorem shareW_abs_le {d : ℝ} {n : ℕ} {f : Multiset ℕ → ℝ} (hf : ∀ t, |f t| ≤ 1)
    (v : ℕ) (X : Poly) : |shareW d n f v X| ≤ 1 := by
  unfold shareW
  split
  · set c : ℕ := ((factors X).filter fun P => (P.natDegree : ℝ) < d * (n : ℝ)).card
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (c : ℝ) + 1)]
    exact div_le_one_of_le₀ ((hf _).trans (by linarith [Nat.cast_nonneg (α := ℝ) c])) (by positivity)
  · norm_num

theorem G_mem_monics {n : ℕ} {a : 𝓚} {h F : Poly}
    (hh_top : h - C (1 - a) * X ^ n ∈ vectors n) (hF : F ∈ monics n) :
    dswG a h F ∈ monics n := by
  rw [← dswM_eq_monics, dswM, mem_image] at hF
  obtain ⟨x, hx, rfl⟩ := hF
  rw [dswV_eq_vectors] at hx
  have h1 : C a * x + (h - C (1 - a) * X ^ n) ∈ vectors n := by
    rw [mem_vectors] at hh_top ⊢
    exact (degree_add_le _ _).trans_lt (max_lt (mem_vectors.mp (scale_mem_vectors a hx)) hh_top)
  have heq : dswG a h (X ^ n + x) = X ^ n + (C a * x + (h - C (1 - a) * X ^ n)) := by
    unfold dswG
    rw [map_sub, map_one]
    ring
  rw [heq, mem_monics]
  exact monicAt_add (monicAt_x n) (mem_vectors.mp h1)

theorem G_inj {a : 𝓚} (ha : a ≠ 0) (h : Poly) : Function.Injective (dswG a h) := by
  intro F₁ F₂ heq
  unfold dswG at heq
  exact mul_left_cancel₀ (C_ne_zero.mpr ha) (add_right_cancel heq)

theorem Z_complex_eq_ofReal (l r : ℝ) (n : ℕ) (G : Poly) :
    (∑ D ∈ (dswUpto n).filter (fun D => D ∣ G ∧ l * (n : ℝ) ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ r * (n : ℝ)),
      (if 2 * D.natDegree = n then (1 / 2 : ℂ) else 1) * dswMu (G / D)) =
    (Z_real l r n G : ℂ) := by
  unfold Z_real dswMu
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun D _ => ?_
  push_cast
  split_ifs <;> simp

theorem complex_to_real_sum {S : Finset Poly} (P : Poly → Prop) (g : Poly → ℝ)
    (f : Multiset ℕ → ℂ) :
    ‖∑ F ∈ S, if P F then f (degType F) * (g F : ℂ) else 0‖ ≤
      |∑ F ∈ S, if P F then (f (degType F)).re * g F else 0| +
      |∑ F ∈ S, if P F then (f (degType F)).im * g F else 0| := by
  set z : ℂ := ∑ F ∈ S, if P F then f (degType F) * (g F : ℂ) else 0
  have hre : z.re = ∑ F ∈ S, if P F then (f (degType F)).re * g F else 0 := by
    dsimp only [z]
    rw [Complex.re_sum]
    refine sum_congr rfl fun F _ => ?_
    split_ifs <;> simp
  have him : z.im = ∑ F ∈ S, if P F then (f (degType F)).im * g F else 0 := by
    dsimp only [z]
    rw [Complex.im_sum]
    refine sum_congr rfl fun F _ => ?_
    split_ifs <;> simp
  rw [← hre, ← him]
  exact Complex.norm_le_abs_re_add_abs_im z

theorem div_eq_divByMonic_of_dvd {D G : Poly} (hD : D.Monic) (hdvd : D ∣ G) :
    G / D = G /ₘ D := by
  obtain ⟨Y, rfl⟩ := hdvd
  rw [mul_divByMonic_cancel_left Y hD]
  have hmod : D * Y % D = 0 :=
    EuclideanDomain.mod_eq_zero.mpr (dvd_mul_right D Y)
  have hdm := EuclideanDomain.div_add_mod (D * Y) D
  rw [hmod, add_zero] at hdm
  exact mul_left_cancel₀ hD.ne_zero hdm

theorem coprime_of_squarefree_mul_affine {a : 𝓚} (ha : a ≠ 0) {h F : Poly}
    (hsq : Squarefree (F * dswG a h F)) :
    IsCoprime F h ∧ IsCoprime (dswG a h F) h ∧ IsCoprime F (dswG a h F) ∧
      Squarefree F ∧ Squarefree (dswG a h F) := by
  rw [squarefree_mul_iff] at hsq
  obtain ⟨hrel, hsqF, hsqG⟩ := hsq
  have hcopFG : IsCoprime F (dswG a h F) := hrel.isCoprime
  have hcopFh : IsCoprime F h := by
    obtain ⟨u, v, huv⟩ := hcopFG
    refine ⟨u + v * C a, v, ?_⟩
    unfold dswG at huv
    linear_combination huv
  have hcopGh : IsCoprime (dswG a h F) h := by
    obtain ⟨u, v, huv⟩ := hcopFG
    refine ⟨v + u * C a⁻¹, -(u * C a⁻¹), ?_⟩
    have ha' : C a⁻¹ * C a = (1 : Poly) := by rw [← C_mul, inv_mul_cancel₀ ha, C_1]
    unfold dswG at huv ⊢
    linear_combination huv + u * F * ha' - u * F * 1
  exact ⟨hcopFh, hcopGh, hcopFG, hsqF, hsqG⟩

theorem mem_dswUpto_iff {n : ℕ} {D : Poly} :
    D ∈ dswUpto n ↔ D.Monic ∧ D.natDegree ≤ n := by
  simp only [dswUpto, dswM_eq_monics, mem_biUnion, mem_range, mem_monics, monicAt]
  constructor
  · rintro ⟨d, hd, hD, hdeg⟩
    exact ⟨hD, by omega⟩
  · rintro ⟨hD, hdeg⟩
    exact ⟨D.natDegree, by omega, hD, rfl⟩

theorem pluck_sum_eq {d : ℝ} {y n : ℕ} {F : Poly} (hd0 : 0 < d) (hd1 : d < 1)
    (hF : F ∈ monics n) (hsq : Squarefree F) (hr : OddGoldbach.rough y F)
    (f : Multiset ℕ → ℝ) :
    (∑ v ∈ primeDegRange d y n, ∑ E ∈ (primes v).filter (· ∣ F), shareW d n f v (F /ₘ E)) =
      if (∃ j ∈ degType F, (j : ℝ) < d * (n : ℝ)) then f (degType F) else 0 := by
  obtain ⟨hFm, hFd⟩ := mem_monics.mp hF
  have hFnz : F ≠ 0 := hFm.ne_zero
  set S := (factors F).filter fun P => (P.natDegree : ℝ) < d * (n : ℝ)
  have hmaps : ∀ P ∈ S, P.natDegree ∈ primeDegRange d y n := by
    intro P hP
    obtain ⟨hPfac, hPlt⟩ := mem_filter.mp hP
    obtain ⟨hPm, hPi, hPdvd⟩ := (mem_factors hFnz).mp hPfac
    have hPy : y < P.natDegree := by
      by_contra hle
      exact hr P (mem_primeSet.mpr ⟨hPm, hPi, by omega⟩) hPdvd
    have hPn : P.natDegree < n := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hlt : (P.natDegree : ℝ) < (n : ℝ) := by nlinarith
      exact_mod_cast hlt
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hPy, hPn⟩, hPlt⟩
  have hfib : ∀ v ∈ primeDegRange d y n,
      S.filter (fun P => P.natDegree = v) = (primes v).filter (· ∣ F) := by
    intro v hv
    have hvlt := (mem_filter.mp hv).2
    ext E
    simp only [S, mem_filter, mem_primes, mem_factors hFnz]
    constructor
    · rintro ⟨⟨⟨hEm, hEi, hEdvd⟩, _⟩, hEdeg⟩
      exact ⟨⟨hEm, hEi, hEdeg⟩, hEdvd⟩
    · rintro ⟨⟨hEm, hEi, hEdeg⟩, hEdvd⟩
      exact ⟨⟨⟨hEm, hEi, hEdvd⟩, by rwa [hEdeg]⟩, hEdeg⟩
  have hrewrite :
      (∑ v ∈ primeDegRange d y n, ∑ E ∈ (primes v).filter (· ∣ F), shareW d n f v (F /ₘ E)) =
      ∑ E ∈ S, shareW d n f E.natDegree (F /ₘ E) := by
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun v hv => ?_
    rw [hfib v hv]
    exact sum_congr rfl fun E hE => by rw [(mem_primes.mp (mem_filter.mp hE).1).2.2]
  rw [hrewrite]
  have hterm : ∀ E ∈ S, shareW d n f E.natDegree (F /ₘ E) = f (degType F) / (S.card : ℝ) := by
    intro E hE
    obtain ⟨hEfac, hElt⟩ := mem_filter.mp hE
    obtain ⟨hEm, hEi, hEdvd⟩ := (mem_factors hFnz).mp hEfac
    obtain ⟨X, hFX⟩ := hEdvd
    have hdiv : F /ₘ E = X := by rw [hFX, mul_divByMonic_cancel_left X hEm]
    rw [hdiv]
    have hXm : X.Monic := hEm.of_mul_monic_left (hFX ▸ hFm)
    have hXnz : X ≠ 0 := hXm.ne_zero
    have hsqEX : Squarefree (E * X) := hFX ▸ hsq
    rw [squarefree_mul_iff] at hsqEX
    obtain ⟨hrelEX, _, hsqX⟩ := hsqEX
    have hEnX : E ∉ factors X := by
      intro hmem
      obtain ⟨_, _, hEdvdX⟩ := (mem_factors hXnz).mp hmem
      exact hEi.not_isUnit (hrelEX (dvd_refl E) hEdvdX)
    have hfacE : factors E = {E} := by
      rw [factors, normalizedFactors_irreducible hEi, hEm.normalize_eq_self]
      simp
    have hfacF : factors F = insert E (factors X) := by
      rw [hFX, Pattern.Degree.factors_mul hEm hXm, hfacE, singleton_union]
    have hnfF : normalizedFactors F = E ::ₘ normalizedFactors X := by
      rw [hFX, normalizedFactors_mul hEm.ne_zero hXnz, normalizedFactors_irreducible hEi,
        hEm.normalize_eq_self, Multiset.singleton_add]
    have htype : E.natDegree ::ₘ degType X = degType F := by
      unfold degType
      rw [hnfF, Multiset.map_cons]
    have hS_eq : S = insert E ((factors X).filter fun P => (P.natDegree : ℝ) < d * (n : ℝ)) := by
      dsimp only [S]
      rw [hfacF, filter_insert, ite_eq_left hElt]
    have hEnS : E ∉ (factors X).filter fun P => (P.natDegree : ℝ) < d * (n : ℝ) :=
      fun hm => hEnX (mem_filter.mp hm).1
    have hcard : (S.card : ℝ) =
        (((factors X).filter fun P => (P.natDegree : ℝ) < d * (n : ℝ)).card : ℝ) + 1 := by
      rw [hS_eq, card_insert_of_notMem hEnS, Nat.cast_add, Nat.cast_one]
    rw [shareW, ite_eq_left hsqX, htype, hcard]
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  have hex_iff : (∃ j ∈ degType F, (j : ℝ) < d * (n : ℝ)) ↔ S.Nonempty := by
    simp only [degType, Multiset.mem_map, S, Finset.Nonempty, mem_filter, factors,
      Multiset.mem_toFinset]
    constructor
    · rintro ⟨j, ⟨P, hP, rfl⟩, hj⟩
      exact ⟨P, hP, hj⟩
    · rintro ⟨P, hP, hPlt⟩
      exact ⟨P.natDegree, ⟨P, hP, rfl⟩, hPlt⟩
  by_cases hne : S.Nonempty
  · rw [ite_eq_left (hex_iff.mpr hne)]
    have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hne).ne'
    exact mul_div_cancel₀ _ hc
  · rw [ite_eq_right (mt hex_iff.mp hne), not_nonempty_iff_eq_empty.mp hne,
      card_empty, Nat.cast_zero, zero_mul]

theorem Z_real_eq_sum_marks {u U : ℝ} {y n : ℕ} {h G : Poly} (hn : 0 < n) (hU : U < 1 / 2)
    (hG : G ∈ monics n) (hsq : Squarefree G) (hr : OddGoldbach.rough y G) (hcop : IsCoprime G h) :
    Z_real u U n G =
      ∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G),
        OddGoldbach.μ (G /ₘ D) := by
  obtain ⟨hGm, hGd⟩ := mem_monics.mp hG
  set T := (dswUpto n).filter fun D =>
    D ∣ G ∧ u * (n : ℝ) ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) ≤ U * (n : ℝ)
  have hmaps : ∀ D ∈ T, D.natDegree ∈ degRange u U n := by
    intro D hD
    obtain ⟨hDup, _, hlo, hhi⟩ := mem_filter.mp hD
    obtain ⟨_, hDdeg⟩ := mem_dswUpto_iff.mp hDup
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hlo, hhi⟩
  have hfib : ∀ u' ∈ degRange u U n,
      T.filter (fun D => D.natDegree = u') = (Slice.marks y u' h).filter (· ∣ G) := by
    intro u' hu'
    obtain ⟨hu'r, hlo, hhi⟩ := mem_filter.mp hu'
    ext D
    simp only [T, Slice.marks, Pattern.Degree.mem_modelSet, mem_filter, mem_dswUpto_iff]
    constructor
    · rintro ⟨⟨⟨hDm, _⟩, hDdvd, _, _⟩, hDdeg⟩
      have hDr : OddGoldbach.rough y D := fun P hP hPD => hr P hP (hPD.trans hDdvd)
      have hDsq : Squarefree D := Squarefree.squarefree_of_dvd hDdvd hsq
      have hDnodup : (normalizedFactors D).Nodup :=
        (squarefree_iff_nodup_normalizedFactors hDm.ne_zero).mp hDsq
      have hDcop : IsCoprime D h := hcop.of_isCoprime_of_dvd_left hDdvd
      exact ⟨⟨⟨hDm, hDdeg, hDr, hDnodup⟩, hDcop⟩, hDdvd⟩
    · rintro ⟨⟨⟨hDm, hDdeg, _, _⟩, _⟩, hDdvd⟩
      have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp hu'r)
      exact ⟨⟨⟨hDm, by omega⟩, hDdvd, by rwa [hDdeg], by rwa [hDdeg]⟩, hDdeg⟩
  unfold Z_real
  change ∑ D ∈ T, _ = _
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun u' hu' => ?_
  rw [hfib u' hu']
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨hDmark, hDdvd⟩ := mem_filter.mp hD
  have hDm : D.Monic := (Slice.marks_monic hDmark).1
  have hDdeg : D.natDegree = u' := (Slice.marks_monic hDmark).2
  have hhi : (u' : ℝ) ≤ U * (n : ℝ) := (mem_filter.mp hu').2.2
  have hnot_half : 2 * D.natDegree ≠ n := by
    intro heq
    have h1 : (2 * D.natDegree : ℝ) = (n : ℝ) := by exact_mod_cast heq
    have h2 : (D.natDegree : ℝ) ≤ U * (n : ℝ) := by rwa [hDdeg]
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    nlinarith
  rw [ite_eq_right hnot_half, one_mul, div_eq_divByMonic_of_dvd hDm hDdvd]
  obtain ⟨Y, hGY⟩ := hDdvd
  have hdiv : G /ₘ D = Y := by rw [hGY, mul_divByMonic_cancel_left Y hDm]
  rw [hdiv]
  have hYm : Y.Monic := hDm.of_mul_monic_left (hGY ▸ hGm)
  have hsqY : Squarefree Y := Squarefree.squarefree_of_dvd ⟨D, by rw [mul_comm, ← hGY]⟩ hsq
  have hnodupY : (normalizedFactors Y).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hYm.ne_zero).mp hsqY
  unfold OddGoldbach.μ
  rw [ite_eq_left hnodupY]

theorem exact_cell_eq_target {d u U : ℝ} {y n : ℕ} {a : 𝓚} {h : Poly}
    (hn : 0 < n) (hd0 : 0 < d) (hd1 : d < 1) (hU : U < 1 / 2)
    (ha : a ≠ 0) (hh_top : h - C (1 - a) * X ^ n ∈ vectors n)
    (f : Multiset ℕ → ℝ) :
    targetRealSum d u U y n a h f =
      ∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n,
        ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * OddGoldbach.μ Y else 0 := by
  have hrhs_fib :
      ∀ v ∈ primeDegRange d y n, ∀ u' ∈ degRange u U n,
        (∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * OddGoldbach.μ Y else 0) =
        ∑ F ∈ monics n,
          let G := dswG a h F
          if dswRough y (F * G) then
            (∑ E ∈ (Slice.outer v h).filter (· ∣ F), shareW d n f v (F /ₘ E)) *
            (∑ D ∈ (Slice.marks y u' h).filter (· ∣ G), OddGoldbach.μ (G /ₘ D))
          else 0 := by
    intro v hv u' hu'
    have hvn : v ≤ n := le_of_lt (mem_Ioo.mp (mem_filter.mp hv).1).2
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hu').1)
    have hstep1 :
        ∀ E ∈ Slice.outer v h, ∀ D ∈ Slice.marks y u' h,
          (∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * OddGoldbach.μ Y else 0) =
          ∑ F ∈ monics n,
            if E ∣ F ∧ D ∣ dswG a h F ∧ dswRough y (F * dswG a h F)
            then shareW d n f v (F /ₘ E) * OddGoldbach.μ (dswG a h F /ₘ D) else 0 := by
      intro E hE D hD
      have hEm : monicAt v E := Slice.outer_monic hE
      have hDm : monicAt u' D := Slice.marks_monic hD
      have hinner : ∀ X ∈ monics (n - v),
          (∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * OddGoldbach.μ Y else 0) =
          if D ∣ dswG a h (E * X) ∧ dswRough y ((E * X) * dswG a h (E * X))
          then shareW d n f v X * OddGoldbach.μ (dswG a h (E * X) /ₘ D) else 0 := by
        intro X hX
        have hEX : E * X ∈ monics n := by
          rw [mem_monics] at hX ⊢
          have hm := monicAt_mul hEm hX
          rwa [Nat.add_sub_of_le hvn] at hm
        have hG : dswG a h (E * X) ∈ monics n := G_mem_monics hh_top hEX
        by_cases hcond : D ∣ dswG a h (E * X) ∧ dswRough y ((E * X) * dswG a h (E * X))
        · rw [ite_eq_left hcond]
          obtain ⟨⟨Y₀, hGY₀⟩, hrEXG⟩ := hcond
          have hY₀m : Y₀ ∈ monics (n - u') := by
            rw [mem_monics] at hG ⊢
            have hmY : Y₀.Monic := hDm.1.of_mul_monic_left (hGY₀ ▸ hG.1)
            have hdeg := hG.2
            rw [hGY₀, natDegree_mul hDm.1.ne_zero hmY.ne_zero, hDm.2] at hdeg
            exact ⟨hmY, by omega⟩
          have hdivY : dswG a h (E * X) /ₘ D = Y₀ := by
            rw [hGY₀, mul_divByMonic_cancel_left Y₀ hDm.1]
          rw [sum_eq_single_of_mem Y₀ hY₀m]
          · rw [hdivY, ite_eq_left ⟨hGY₀, hGY₀ ▸ hrEXG⟩]
          · intro Y _ hne
            exact ite_eq_right fun hc => hne (mul_left_cancel₀ hDm.1.ne_zero (hc.1.symm.trans hGY₀))
        · rw [ite_eq_right hcond]
          refine sum_eq_zero fun Y _ => ite_eq_right fun hc => hcond ?_
          have hGeq : dswG a h (E * X) = D * Y := hc.1
          exact ⟨⟨Y, hGeq⟩, hGeq.symm ▸ hc.2⟩
      rw [sum_congr rfl hinner]
      let g : Poly → Poly := fun X => E * X
      have hginj : Function.Injective g := fun X₁ X₂ he => mul_left_cancel₀ hEm.1.ne_zero he
      have hgmaps : (monics (n - v)).image g = (monics n).filter (E ∣ ·) := by
        ext F
        simp only [mem_image, mem_filter, g]
        constructor
        · rintro ⟨X, hX, rfl⟩
          have hEX : E * X ∈ monics n := by
            rw [mem_monics] at hX ⊢
            have hm := monicAt_mul hEm hX
            rwa [Nat.add_sub_of_le hvn] at hm
          exact ⟨hEX, dvd_mul_right E X⟩
        · rintro ⟨hF, ⟨X, rfl⟩⟩
          have hXm : X ∈ monics (n - v) := by
            rw [mem_monics] at hF ⊢
            have hmX : X.Monic := hEm.1.of_mul_monic_left hF.1
            have hdeg := hF.2
            rw [natDegree_mul hEm.1.ne_zero hmX.ne_zero, hEm.2] at hdeg
            exact ⟨hmX, by omega⟩
          exact ⟨X, hXm, rfl⟩
      have hsum_img :
          (∑ X ∈ monics (n - v),
            if D ∣ dswG a h (E * X) ∧ dswRough y ((E * X) * dswG a h (E * X))
            then shareW d n f v X * OddGoldbach.μ (dswG a h (E * X) /ₘ D) else 0) =
          ∑ F ∈ (monics n).filter (E ∣ ·),
            if D ∣ dswG a h F ∧ dswRough y (F * dswG a h F)
            then shareW d n f v (F /ₘ E) * OddGoldbach.μ (dswG a h F /ₘ D) else 0 := by
        rw [← hgmaps, sum_image (fun X₁ _ X₂ _ he => hginj he)]
        refine sum_congr rfl fun X _ => ?_
        simp only [g, mul_divByMonic_cancel_left X hEm.1]
      rw [hsum_img, sum_filter]
      refine sum_congr rfl fun F _ => ?_
      by_cases hEF : E ∣ F <;> simp [hEF]
    have hsum1 :
        (∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * OddGoldbach.μ Y else 0) =
        ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h, ∑ F ∈ monics n,
          if E ∣ F ∧ D ∣ dswG a h F ∧ dswRough y (F * dswG a h F)
          then shareW d n f v (F /ₘ E) * OddGoldbach.μ (dswG a h F /ₘ D) else 0 :=
      sum_congr rfl fun E hE => sum_congr rfl fun D hD => hstep1 E hE D hD
    rw [hsum1]
    simp_rw [sum_comm (s := Slice.marks y u' h) (t := monics n)]
    rw [sum_comm (s := Slice.outer v h) (t := monics n)]
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : dswRough y (F * dswG a h F)
    · rw [ite_eq_left hr, sum_mul]
      simp_rw [mul_sum, sum_filter]
      refine sum_congr rfl fun E _ => ?_
      by_cases hEF : E ∣ F
      · rw [ite_eq_left hEF]
        refine sum_congr rfl fun D _ => ?_
        by_cases hDG : D ∣ dswG a h F <;> simp [hr, hEF, hDG]
      · rw [ite_eq_right hEF]
        exact sum_eq_zero fun D _ => ite_eq_right fun hc => hEF hc.1
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun E _ => sum_eq_zero fun D _ => ite_eq_right fun hc => hr hc.2.2
  have houter :
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n,
        ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * OddGoldbach.μ Y else 0) =
      ∑ F ∈ monics n,
        let G := dswG a h F
        if dswRough y (F * G) then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
            shareW d n f v (F /ₘ E)) *
          (∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G),
            OddGoldbach.μ (G /ₘ D))
        else 0 := by
    rw [sum_congr rfl fun v hv => sum_congr rfl fun u' hu' => hrhs_fib v hv u' hu']
    simp_rw [sum_comm (s := degRange u U n) (t := monics n)]
    rw [sum_comm (s := primeDegRange d y n) (t := monics n)]
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : dswRough y (F * dswG a h F)
    · rw [ite_eq_left hr, sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u' _ => ?_
      rw [ite_eq_left hr]
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun v _ => sum_eq_zero fun u' _ => ite_eq_right hr
  rw [houter]
  unfold targetRealSum
  refine sum_congr rfl fun F hF => ?_
  by_cases hr : dswRough y (F * dswG a h F)
  · rw [ite_eq_left hr]
    obtain ⟨hsqFG, hroughFG⟩ := (dswRough_iff y (F * dswG a h F)).mp hr
    obtain ⟨hcopFh, hcopGh, _, hsqF, hsqG⟩ := coprime_of_squarefree_mul_affine ha hsqFG
    have hroughF : OddGoldbach.rough y F := (rough_mul.mp hroughFG).1
    have hroughG : OddGoldbach.rough y (dswG a h F) := (rough_mul.mp hroughFG).2
    have hG : dswG a h F ∈ monics n := G_mem_monics hh_top hF
    have hZ := Z_real_eq_sum_marks (u := u) hn hU hG hsqG hroughG hcopGh
    have hfiltE : ∀ v, (Slice.outer v h).filter (· ∣ F) = (primes v).filter (· ∣ F) := by
      intro v
      ext E
      simp only [Slice.outer, mem_filter]
      exact ⟨fun ⟨⟨hE, _⟩, hd⟩ => ⟨hE, hd⟩,
        fun ⟨hE, hd⟩ => ⟨⟨hE, hcopFh.of_isCoprime_of_dvd_left hd⟩, hd⟩⟩
    simp_rw [hfiltE]
    rw [pluck_sum_eq hd0 hd1 hF hsqF hroughF f, ← hZ]
    by_cases hex : ∃ j ∈ degType F, (j : ℝ) < d * (n : ℝ)
    · rw [ite_eq_left ⟨hr, hex⟩, ite_eq_left hex]
    · rw [ite_eq_right (fun hc => hex hc.2), ite_eq_right hex, zero_mul]
  · rw [ite_eq_right (fun hc => hr hc.1), ite_eq_right hr]

theorem shared_bound_general {n y : ℕ} {h : Poly} (hh0 : h ≠ 0) (hh_deg : h.natDegree ≤ n) :
    (((Pattern.Degree.rawSet y n).filter fun F => ¬ IsCoprime h F).card : ℝ) ≤
      (n : ℝ) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y := by
  set S := (Pattern.Degree.rawSet y n).filter fun F => ¬ IsCoprime h F
  have hsub : S ⊆ ((factors h).filter fun P => y < P.natDegree).biUnion
      fun P => (monics n).filter (P ∣ ·) := by
    intro F hF
    obtain ⟨hFraw, hnc⟩ := mem_filter.mp hF
    obtain ⟨hFm, hFr⟩ := mem_filter.mp hFraw
    have hFmon := (mem_monics.mp hFm).1
    have hnc' : ¬ IsCoprime F h := fun hc => hnc hc.symm
    obtain ⟨P, hPF, hPh⟩ := shared_factor hFmon hnc'
    obtain ⟨hPm, hPi, hPdF⟩ := (mem_factors hFmon.ne_zero).mp hPF
    have hPy : y < P.natDegree := by
      by_contra hle
      exact hFr P (mem_primeSet.mpr ⟨hPm, hPi, by omega⟩) hPdF
    exact mem_biUnion.mpr ⟨P, mem_filter.mpr ⟨(mem_factors hh0).mpr ⟨hPm, hPi, hPh⟩, hPy⟩,
      mem_filter.mpr ⟨hFm, hPdF⟩⟩
  have hcard_mult : ∀ P ∈ (factors h).filter (fun P => y < P.natDegree),
      (((monics n).filter (P ∣ ·)).card : ℝ) ≤ (𝓺 : ℝ) ^ n * Pattern.Degree.tail y := by
    intro P hP
    obtain ⟨hPfac, hPy⟩ := mem_filter.mp hP
    obtain ⟨hPm, _, _⟩ := (mem_factors hh0).mp hPfac
    by_cases hPn : P.natDegree ≤ n
    · have hbij : ((monics n).filter (P ∣ ·)).card ≤ (monics (n - P.natDegree)).card := by
        refine card_le_card_of_injOn (fun F => F /ₘ P) ?_ ?_
        · intro F hF
          obtain ⟨hFm, ⟨Q, rfl⟩⟩ := mem_filter.mp hF
          dsimp only
          rw [mul_divByMonic_cancel_left Q hPm]
          rw [mem_monics] at hFm
          rw [Finset.mem_coe, mem_monics]
          have hQm : Q.Monic := hPm.of_mul_monic_left hFm.1
          have hdeg := hFm.2
          rw [natDegree_mul hPm.ne_zero hQm.ne_zero] at hdeg
          exact ⟨hQm, by omega⟩
        · intro F₁ hF₁ F₂ hF₂ he
          obtain ⟨Q₁, hQ₁⟩ := (mem_filter.mp hF₁).2
          obtain ⟨Q₂, hQ₂⟩ := (mem_filter.mp hF₂).2
          dsimp only at he
          rw [hQ₁, hQ₂, mul_divByMonic_cancel_left Q₁ hPm, mul_divByMonic_cancel_left Q₂ hPm] at he
          rw [hQ₁, hQ₂, he]
      have hpow : (𝓺 : ℝ) ^ (n - P.natDegree) ≤ (𝓺 : ℝ) ^ n * Pattern.Degree.tail y := by
        rw [Pattern.Degree.tail, mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < (𝓺 : ℝ) ^ y),
          ← pow_add]
        exact pow_le_pow_right₀ order_gt_one_real.le (by omega)
      rw [card_monics] at hbij
      exact (Nat.cast_le.mpr hbij).trans (by exact_mod_cast hpow)
    · have hempty : (monics n).filter (P ∣ ·) = ∅ := by
        refine eq_empty_of_forall_notMem fun F hF => ?_
        obtain ⟨hFm, hPd⟩ := mem_filter.mp hF
        have hle := natDegree_le_of_dvd hPd (mem_monics.mp hFm).1.ne_zero
        rw [(mem_monics.mp hFm).2] at hle
        omega
      rw [hempty, card_empty, Nat.cast_zero]
      exact mul_nonneg (by positivity) (Pattern.Degree.tail_pos y).le
  have hcard1 : (S.card : ℝ) ≤
      ∑ P ∈ (factors h).filter (fun P => y < P.natDegree), (((monics n).filter (P ∣ ·)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine hcard1.trans ((sum_le_sum hcard_mult).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hfc : (((factors h).filter fun P => y < P.natDegree).card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((card_le_card (filter_subset _ _)).trans (factors_card hh0)).trans hh_deg
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hfc
    (mul_nonneg (by positivity : (0 : ℝ) ≤ (𝓺 : ℝ) ^ n) (Pattern.Degree.tail_pos y).le)

theorem bad_pairs_count {n y : ℕ} {a : 𝓚} {h : Poly} (ha : a ≠ 0) (hh0 : h ≠ 0)
    (hh_top : h - C (1 - a) * X ^ n ∈ vectors n) :
    (((monics n).filter fun F =>
      OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) ∧
        ¬ Squarefree (F * dswG a h F)).card : ℝ) ≤
      (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y := by
  have hh_deg : h.natDegree ≤ n := h_natDegree_le hh_top
  set B := (monics n).filter fun F =>
    OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) ∧ ¬ Squarefree (F * dswG a h F)
  set B₁ := Pattern.Degree.rawSet y n \ Pattern.Degree.modelSet y n
  set B₂ := (Pattern.Degree.rawSet y n).filter fun F => ¬ IsCoprime h F
  set B₃ := (monics n).filter fun F => dswG a h F ∈ B₁
  have hsub : B ⊆ B₁ ∪ B₂ ∪ B₃ := by
    intro F hF
    obtain ⟨hFm, hrF, hrG, hnsq⟩ := mem_filter.mp hF
    have hFraw : F ∈ Pattern.Degree.rawSet y n := mem_filter.mpr ⟨hFm, hrF⟩
    have hGm : dswG a h F ∈ monics n := G_mem_monics hh_top hFm
    have hGraw : dswG a h F ∈ Pattern.Degree.rawSet y n := mem_filter.mpr ⟨hGm, hrG⟩
    by_cases hsqF : Squarefree F
    · by_cases hsqG : Squarefree (dswG a h F)
      · have hncFG : ¬ IsCoprime F (dswG a h F) := fun hc =>
          hnsq (squarefree_mul_iff.mpr ⟨hc.isRelPrime, hsqF, hsqG⟩)
        have hncFh : ¬ IsCoprime h F := by
          intro hc
          apply hncFG
          obtain ⟨u, v, huv⟩ := hc
          refine ⟨v - u * C a, u, ?_⟩
          unfold dswG
          linear_combination huv
        exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hFraw, hncFh⟩))
      · have hnmod : dswG a h F ∉ Pattern.Degree.modelSet y n := fun hm =>
          hsqG ((squarefree_iff_nodup_normalizedFactors (mem_monics.mp hGm).1.ne_zero).mpr
            (Pattern.Degree.mem_modelSet.mp hm).2.2.2)
        exact mem_union_right _ (mem_filter.mpr ⟨hFm, mem_sdiff.mpr ⟨hGraw, hnmod⟩⟩)
    · have hnmod : F ∉ Pattern.Degree.modelSet y n := fun hm =>
        hsqF ((squarefree_iff_nodup_normalizedFactors (mem_monics.mp hFm).1.ne_zero).mpr
          (Pattern.Degree.mem_modelSet.mp hm).2.2.2)
      exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hFraw, hnmod⟩))
  have hB3_card : B₃.card ≤ B₁.card := by
    refine card_le_card_of_injOn (dswG a h) (fun F hF => (mem_filter.mp hF).2)
      (fun _ _ _ _ he => G_inj ha h he)
  have hcard : (B.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) + (B₁.card : ℝ) := by
    have hnat : B.card ≤ B₁.card + B₂.card + B₁.card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_union_le _ _) hB3_card))
    exact_mod_cast hnat
  have h1 := Pattern.Degree.repeats_bound y n
  have h2 := shared_bound_general (y := y) hh0 hh_deg
  have h3 : (n : ℝ) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y ≤
      ((n : ℝ) + 1) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y := by
    have ht := Pattern.Degree.tail_pos y
    nlinarith [show (0 : ℝ) ≤ (𝓺 : ℝ) ^ n * Pattern.Degree.tail y by positivity]
  linarith

set_option maxHeartbeats 1500000 in
theorem targetRealSum_sub_relaxed_le {d u U : ℝ} {y n Q : ℕ} {a : 𝓚} {h : Poly}
    (hn : 0 < n) (hd0 : 0 < d) (hd1 : d < 1) (hU : U < 1 / 2)
    (ha : a ≠ 0) (hh0 : h ≠ 0) (hh_top : h - C (1 - a) * X ^ n ∈ vectors n)
    (hQ : n / (y + 1) ≤ Q) (f : Multiset ℕ → ℝ) (hf : ∀ t, |f t| ≤ 1) :
    |targetRealSum d u U y n a h f -
      ∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, relaxedCell d y n a h f v u'| ≤
      (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y := by
  rw [exact_cell_eq_target hn hd0 hd1 hU ha hh_top f]
  have hrel_fib :
      ∀ v ∈ primeDegRange d y n, ∀ u' ∈ degRange u U n,
        relaxedCell d y n a h f v u' =
        ∑ F ∈ monics n,
          let G := dswG a h F
          if OddGoldbach.rough y F ∧ OddGoldbach.rough y G then
            (∑ E ∈ (Slice.outer v h).filter (· ∣ F), shareW d n f v (F /ₘ E)) *
            (∑ D ∈ (Slice.marks y u' h).filter (· ∣ G), OddGoldbach.μ (G /ₘ D))
          else 0 := by
    intro v hv u' hu'
    have hvn : v ≤ n := le_of_lt (mem_Ioo.mp (mem_filter.mp hv).1).2
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hu').1)
    have hstep1 :
        ∀ E ∈ Slice.outer v h, ∀ D ∈ Slice.marks y u' h,
          (∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
            then shareW d n f v X * OddGoldbach.μ Y else 0) =
          ∑ F ∈ monics n,
            if E ∣ F ∧ D ∣ dswG a h F ∧ OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
            then shareW d n f v (F /ₘ E) * OddGoldbach.μ (dswG a h F /ₘ D) else 0 := by
      intro E hE D hD
      have hEm : monicAt v E := Slice.outer_monic hE
      have hDm : monicAt u' D := Slice.marks_monic hD
      have hinner : ∀ X ∈ monics (n - v),
          (∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
            then shareW d n f v X * OddGoldbach.μ Y else 0) =
          if D ∣ dswG a h (E * X) ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (dswG a h (E * X))
          then shareW d n f v X * OddGoldbach.μ (dswG a h (E * X) /ₘ D) else 0 := by
        intro X hX
        have hEX : E * X ∈ monics n := by
          rw [mem_monics] at hX ⊢
          have hm := monicAt_mul hEm hX
          rwa [Nat.add_sub_of_le hvn] at hm
        have hG : dswG a h (E * X) ∈ monics n := G_mem_monics hh_top hEX
        by_cases hcond : D ∣ dswG a h (E * X) ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (dswG a h (E * X))
        · rw [ite_eq_left hcond]
          obtain ⟨⟨Y₀, hGY₀⟩, hrEX, hrG⟩ := hcond
          have hY₀m : Y₀ ∈ monics (n - u') := by
            rw [mem_monics] at hG ⊢
            have hmY : Y₀.Monic := hDm.1.of_mul_monic_left (hGY₀ ▸ hG.1)
            have hdeg := hG.2
            rw [hGY₀, natDegree_mul hDm.1.ne_zero hmY.ne_zero, hDm.2] at hdeg
            exact ⟨hmY, by omega⟩
          have hdivY : dswG a h (E * X) /ₘ D = Y₀ := by
            rw [hGY₀, mul_divByMonic_cancel_left Y₀ hDm.1]
          rw [sum_eq_single_of_mem Y₀ hY₀m]
          · rw [hdivY, ite_eq_left ⟨hGY₀, hrEX, hGY₀ ▸ hrG⟩]
          · intro Y _ hne
            exact ite_eq_right fun hc => hne (mul_left_cancel₀ hDm.1.ne_zero (hc.1.symm.trans hGY₀))
        · rw [ite_eq_right hcond]
          refine sum_eq_zero fun Y _ => ite_eq_right fun hc => hcond ?_
          have hGeq : dswG a h (E * X) = D * Y := hc.1
          exact ⟨⟨Y, hGeq⟩, hc.2.1, hGeq.symm ▸ hc.2.2⟩
      rw [sum_congr rfl hinner]
      let g : Poly → Poly := fun X => E * X
      have hginj : Function.Injective g := fun X₁ X₂ he => mul_left_cancel₀ hEm.1.ne_zero he
      have hgmaps : (monics (n - v)).image g = (monics n).filter (E ∣ ·) := by
        ext F
        simp only [mem_image, mem_filter, g]
        constructor
        · rintro ⟨X, hX, rfl⟩
          have hEX : E * X ∈ monics n := by
            rw [mem_monics] at hX ⊢
            have hm := monicAt_mul hEm hX
            rwa [Nat.add_sub_of_le hvn] at hm
          exact ⟨hEX, dvd_mul_right E X⟩
        · rintro ⟨hF, ⟨X, rfl⟩⟩
          have hXm : X ∈ monics (n - v) := by
            rw [mem_monics] at hF ⊢
            have hmX : X.Monic := hEm.1.of_mul_monic_left hF.1
            have hdeg := hF.2
            rw [natDegree_mul hEm.1.ne_zero hmX.ne_zero, hEm.2] at hdeg
            exact ⟨hmX, by omega⟩
          exact ⟨X, hXm, rfl⟩
      have hsum_img :
          (∑ X ∈ monics (n - v),
            if D ∣ dswG a h (E * X) ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (dswG a h (E * X))
            then shareW d n f v X * OddGoldbach.μ (dswG a h (E * X) /ₘ D) else 0) =
          ∑ F ∈ (monics n).filter (E ∣ ·),
            if D ∣ dswG a h F ∧ OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
            then shareW d n f v (F /ₘ E) * OddGoldbach.μ (dswG a h F /ₘ D) else 0 := by
        rw [← hgmaps, sum_image (fun X₁ _ X₂ _ he => hginj he)]
        refine sum_congr rfl fun X _ => ?_
        simp only [g, mul_divByMonic_cancel_left X hEm.1]
      rw [hsum_img, sum_filter]
      refine sum_congr rfl fun F _ => ?_
      by_cases hEF : E ∣ F <;> simp [hEF]
    unfold relaxedCell
    rw [sum_congr rfl fun E hE => sum_congr rfl fun D hD => hstep1 E hE D hD]
    simp_rw [sum_comm (s := Slice.marks y u' h) (t := monics n)]
    rw [sum_comm (s := Slice.outer v h) (t := monics n)]
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
    · rw [ite_eq_left hr, sum_mul]
      simp_rw [mul_sum, sum_filter]
      refine sum_congr rfl fun E _ => ?_
      by_cases hEF : E ∣ F
      · rw [ite_eq_left hEF]
        refine sum_congr rfl fun D _ => ?_
        by_cases hDG : D ∣ dswG a h F <;> simp [hr, hEF, hDG]
      · rw [ite_eq_right hEF]
        exact sum_eq_zero fun D _ => ite_eq_right fun hc => hEF hc.1
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun E _ => sum_eq_zero fun D _ => ite_eq_right fun hc => hr hc.2.2
  have hex_fib :
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n,
        ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
          ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ dswRough y ((E * X) * (D * Y))
            then shareW d n f v X * OddGoldbach.μ Y else 0) =
      ∑ F ∈ monics n,
        let G := dswG a h F
        if dswRough y (F * G) then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
            shareW d n f v (F /ₘ E)) *
          (∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G),
            OddGoldbach.μ (G /ₘ D))
        else 0 := by
    rw [← exact_cell_eq_target hn hd0 hd1 hU ha hh_top f]
    unfold targetRealSum
    refine sum_congr rfl fun F hF => ?_
    by_cases hr : dswRough y (F * dswG a h F)
    · rw [ite_eq_left hr]
      obtain ⟨hsqFG, hroughFG⟩ := (dswRough_iff y (F * dswG a h F)).mp hr
      obtain ⟨hcopFh, hcopGh, _, hsqF, hsqG⟩ := coprime_of_squarefree_mul_affine ha hsqFG
      have hroughF : OddGoldbach.rough y F := (rough_mul.mp hroughFG).1
      have hroughG : OddGoldbach.rough y (dswG a h F) := (rough_mul.mp hroughFG).2
      have hG : dswG a h F ∈ monics n := G_mem_monics hh_top hF
      have hZ := Z_real_eq_sum_marks (u := u) hn hU hG hsqG hroughG hcopGh
      have hfiltE : ∀ v, (Slice.outer v h).filter (· ∣ F) = (primes v).filter (· ∣ F) := by
        intro v
        ext E
        simp only [Slice.outer, mem_filter]
        exact ⟨fun ⟨⟨hE, _⟩, hd⟩ => ⟨hE, hd⟩,
          fun ⟨hE, hd⟩ => ⟨⟨hE, hcopFh.of_isCoprime_of_dvd_left hd⟩, hd⟩⟩
      simp_rw [hfiltE]
      rw [pluck_sum_eq hd0 hd1 hF hsqF hroughF f, ← hZ]
      by_cases hex : ∃ j ∈ degType F, (j : ℝ) < d * (n : ℝ)
      · rw [ite_eq_left ⟨hr, hex⟩, ite_eq_left hex]
      · rw [ite_eq_right (fun hc => hex hc.2), ite_eq_right hex, zero_mul]
    · rw [ite_eq_right (fun hc => hr hc.1), ite_eq_right hr]
  have hrel_tot :
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ degRange u U n, relaxedCell d y n a h f v u') =
      ∑ F ∈ monics n,
        let G := dswG a h F
        if OddGoldbach.rough y F ∧ OddGoldbach.rough y G then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
            shareW d n f v (F /ₘ E)) *
          (∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G),
            OddGoldbach.μ (G /ₘ D))
        else 0 := by
    rw [sum_congr rfl fun v hv => sum_congr rfl fun u' hu' => hrel_fib v hv u' hu']
    simp_rw [sum_comm (s := degRange u U n) (t := monics n)]
    rw [sum_comm (s := primeDegRange d y n) (t := monics n)]
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
    · rw [ite_eq_left hr, sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u' _ => ?_
      rw [ite_eq_left hr]
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun v _ => sum_eq_zero fun u' _ => ite_eq_right hr
  rw [hex_fib, hrel_tot, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  set B := (monics n).filter fun F =>
    OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) ∧ ¬ Squarefree (F * dswG a h F)
  have hpt : ∀ F ∈ monics n,
      |(if dswRough y (F * dswG a h F) then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
            shareW d n f v (F /ₘ E)) *
          (∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ dswG a h F),
            OddGoldbach.μ (dswG a h F /ₘ D))
        else 0) -
       (if OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
            shareW d n f v (F /ₘ E)) *
          (∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ dswG a h F),
            OddGoldbach.μ (dswG a h F /ₘ D))
        else 0)| ≤
      if F ∈ B then (n : ℝ) * (2 : ℝ) ^ Q else 0 := by
    intro F hF
    rw [dswRough_iff, rough_mul]
    by_cases hr : OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
    · by_cases hsq : Squarefree (F * dswG a h F)
      · rw [ite_eq_left ⟨hsq, hr⟩, ite_eq_left hr, sub_self, abs_zero]
        split_ifs <;> positivity
      · have hFB : F ∈ B := mem_filter.mpr ⟨hF, hr.1, hr.2, hsq⟩
        rw [ite_eq_right (fun hc => hsq hc.1), ite_eq_left hr, ite_eq_left hFB,
          zero_sub, abs_neg, abs_mul]
        have hFmon := mem_monics.mp hF
        have hGmon := mem_monics.mp (G_mem_monics hh_top hF)
        have hE_bound :
            |∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
              shareW d n f v (F /ₘ E)| ≤ (n : ℝ) := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_sum fun v _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun E _ => shareW_abs_le hf v (F /ₘ E))).trans ?_
          simp only [sum_const, nsmul_eq_mul, mul_one]
          have hdisj : (primeDegRange d y n : Set ℕ).PairwiseDisjoint
              fun v => (Slice.outer v h).filter (· ∣ F) := by
            intro v₁ _ v₂ _ hne
            change Disjoint ((Slice.outer v₁ h).filter (· ∣ F)) ((Slice.outer v₂ h).filter (· ∣ F))
            rw [Finset.disjoint_left]
            intro E hE₁ hE₂
            have hd1 := (Slice.outer_monic (mem_filter.mp hE₁).1).2
            have hd2 := (Slice.outer_monic (mem_filter.mp hE₂).1).2
            exact hne (hd1.symm.trans hd2)
          have hsubF : (primeDegRange d y n).biUnion (fun v => (Slice.outer v h).filter (· ∣ F)) ⊆
              factors F := by
            intro E hE
            obtain ⟨v, _, hEv⟩ := mem_biUnion.mp hE
            obtain ⟨hEo, hEd⟩ := mem_filter.mp hEv
            obtain ⟨hEm, hEi, _⟩ := mem_primes.mp (mem_filter.mp hEo).1
            exact (mem_factors hFmon.1.ne_zero).mpr ⟨hEm, hEi, hEd⟩
          have hnat : (∑ v ∈ primeDegRange d y n, ((Slice.outer v h).filter (· ∣ F)).card) ≤ n := by
            rw [← card_biUnion hdisj]
            exact (card_le_card hsubF).trans ((factors_card hFmon.1.ne_zero).trans hFmon.2.le)
          exact_mod_cast hnat
        have hD_bound :
            |∑ u' ∈ degRange u U n, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ dswG a h F),
              OddGoldbach.μ (dswG a h F /ₘ D)| ≤ (2 : ℝ) ^ Q := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_sum fun u' _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun D _ => mu_le (dswG a h F /ₘ D))).trans ?_
          simp only [sum_const, nsmul_eq_mul, mul_one]
          have hdisj : (degRange u U n : Set ℕ).PairwiseDisjoint
              fun u' => (Slice.marks y u' h).filter (· ∣ dswG a h F) := by
            intro u₁ _ u₂ _ hne
            change Disjoint ((Slice.marks y u₁ h).filter (· ∣ dswG a h F)) ((Slice.marks y u₂ h).filter (· ∣ dswG a h F))
            rw [Finset.disjoint_left]
            intro D hD₁ hD₂
            have hd1 := (Slice.marks_monic (mem_filter.mp hD₁).1).2
            have hd2 := (Slice.marks_monic (mem_filter.mp hD₂).1).2
            exact hne (hd1.symm.trans hd2)
          set U_div := (degRange u U n).biUnion fun u' => (Slice.marks y u' h).filter (· ∣ dswG a h F)
          have hU_card : U_div.card ≤ 2 ^ Q := by
            refine (rough_divisors (a := y) hGmon.1.ne_zero ?_).trans
              (Nat.pow_le_pow_right (by decide) (by rw [hGmon.2]; exact hQ))
            intro D hD
            obtain ⟨u', _, hDu'⟩ := mem_biUnion.mp hD
            obtain ⟨hDm, hDd⟩ := mem_filter.mp hDu'
            exact ⟨(Slice.marks_monic hDm).1, hDd, Slice.marks_rough hDm⟩
          have hnat : (∑ u' ∈ degRange u U n, ((Slice.marks y u' h).filter (· ∣ dswG a h F)).card) ≤ 2 ^ Q := by
            rw [← card_biUnion hdisj]
            exact hU_card
          exact_mod_cast hnat
        exact mul_le_mul hE_bound hD_bound (abs_nonneg _) (Nat.cast_nonneg n)
    · rw [ite_eq_right (fun hc => hr hc.2), ite_eq_right hr, sub_self, abs_zero]
      split_ifs <;> positivity
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_filter]
  have hfeq : (monics n).filter (· ∈ B) = B := by
    ext F
    simp only [mem_filter, B]
    tauto
  rw [hfeq, sum_const, nsmul_eq_mul, mul_comm (B.card : ℝ)]
  have hbad := bad_pairs_count (y := y) ha hh0 hh_top
  calc
    (n : ℝ) * (2 : ℝ) ^ Q * (B.card : ℝ)
        ≤ (n : ℝ) * (2 : ℝ) ^ Q * ((3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y) :=
          mul_le_mul_of_nonneg_left hbad (by positivity)
    _ = (n : ℝ) * (2 : ℝ) ^ Q * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y := by ring

theorem floor_div_le_Q {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    n / (⌊κ * (n : ℝ)⌋₊ + 1) ≤ ⌊1 / κ⌋₊ := by
  have h1 : 1 / κ < (⌊1 / κ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
  have h2 : κ * (n : ℝ) < (⌊κ * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (κ * (n : ℝ))
  have hprod : (n : ℝ) < ((⌊1 / κ⌋₊ : ℝ) + 1) * ((⌊κ * (n : ℝ)⌋₊ : ℝ) + 1) := by
    have hmul := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    have heq : (1 / κ) * (κ * (n : ℝ)) = (n : ℝ) := by
      rw [← mul_assoc, one_div_mul_cancel hκ.ne', one_mul]
    linarith
  have hnat : n < (⌊1 / κ⌋₊ + 1) * (⌊κ * (n : ℝ)⌋₊ + 1) := by exact_mod_cast hprod
  have hlt : n / (⌊κ * (n : ℝ)⌋₊ + 1) < ⌊1 / κ⌋₊ + 1 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by simpa only [Nat.succ_eq_add_one, mul_comm] using hnat)
  omega

theorem kappa_le_y_succ_div {κ : ℝ} (_hκ : 0 < κ) {n : ℕ} (hn : 1 ≤ n) :
    κ ≤ ((⌊κ * (n : ℝ)⌋₊ : ℝ) + 1) / (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hn0]
  exact (Nat.lt_floor_add_one (κ * (n : ℝ))).le

theorem half_kappa_n_le_y {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 2 / κ ≤ (n : ℝ)) :
    (κ / 2) * (n : ℝ) ≤ (⌊κ * (n : ℝ)⌋₊ : ℝ) := by
  have h1 : κ * (n : ℝ) < (⌊κ * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (κ * (n : ℝ))
  have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by
    rwa [div_le_iff₀ hκ, mul_comm] at hn
  linarith

theorem avoid_lower_n {y n : ℕ} (hy : 1 ≤ y) (hyn : y ≤ n) (h : Poly) :
    (euler 1) ^ 2 / (4 * (n : ℝ) ^ 2) ≤ OddGoldbach.avoid y h := by
  have hfl := avoid_floor h hy
  have hyn' : (y : ℝ) ≤ (n : ℝ) := by exact_mod_cast hyn
  have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hn0 : (0 : ℝ) < (n : ℝ) := hy0.trans_le hyn'
  have hsq : (y : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hy0.le hyn' 2
  have h1 : (euler 1) ^ 2 / 4 ≤ (n : ℝ) ^ 2 * OddGoldbach.avoid y h :=
    hfl.trans (mul_le_mul_of_nonneg_right hsq (avoid_positive y h).le)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ) ^ 2)]
  linarith

end

end DswLeastPrime

end
