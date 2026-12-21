import Conjectures.TwinPrimes.OddtwinFourMarginCell
import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable
import Conjectures.Goldbach.DswCubic.Char3UnsignedClosure05
import Conjectures.Goldbach.DswCubic.Char3ConcreteUnsigned
import Conjectures.Goldbach.DswCubic.ModelDecay

namespace OddtwinElemDiscProof

open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ClosureAssembly Conjectures.Goldbach.DswCubic.ModelDecay
open DswCubicOT.Char3UnsignedClosure DswCubicOT.Char3ConcreteUnsigned DswCubicOT.ExactIdentities
open scoped Classical BigOperators

noncomputable section

private lemma ringChar_ge_three {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    3 ≤ ringChar F := by
  have hp2 := (CharP.char_is_prime F (ringChar F)).two_le
  have hne : ringChar F ≠ 2 := by
    intro h
    apply h2
    have hcast := CharP.cast_eq_zero F (ringChar F)
    rw [h] at hcast
    simpa using hcast
  omega

private lemma card_ge_three {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    3 ≤ Fintype.card F := by
  have hp3 : 3 ≤ ringChar F := ringChar_ge_three h2
  have hdvd : ringChar F ∣ Fintype.card F := by
    have hord : addOrderOf (1 : F) = ringChar F :=
      CharP.eq F (CharP.addOrderOf_one F) inferInstance
    rw [← hord]
    exact addOrderOf_dvd_card
  exact hp3.trans (Nat.le_of_dvd Fintype.card_pos hdvd)

private lemma abel_sum_affine (α β : ℝ) (g : ℕ → ℝ) (n u₀ u₁ : ℕ) (hle : u₀ ≤ u₁) :
    (∑ u' ∈ Icc u₀ u₁, (α * ((u' : ℝ) / (n : ℝ)) + β) * g u') =
      (α * ((u₁ : ℝ) / (n : ℝ)) + β) * (∑ u' ∈ Icc u₀ u₁, g u') -
      (α / (n : ℝ)) * ∑ m ∈ Ico u₀ u₁, (∑ u' ∈ Icc u₀ m, g u') := by
  induction u₁, hle using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton, sum_singleton, Ico_self, sum_empty, mul_zero, sub_zero]
  | succ m hm ih =>
    have hIcc : Icc u₀ (m + 1) = insert (m + 1) (Icc u₀ m) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    have hnot1 : m + 1 ∉ Icc u₀ m := by simp
    have hIco : Ico u₀ (m + 1) = insert m (Ico u₀ m) := by
      ext d; simp only [mem_Ico, mem_insert]; omega
    have hnot2 : m ∉ Ico u₀ m := by simp
    rw [hIcc, sum_insert hnot1, sum_insert hnot1, ih, hIco, sum_insert hnot2]
    push_cast
    ring

private lemma ZRawType_eq_sum_slices {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p]
    (hp : 3 ≤ p) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1 / 2)
    {n u₀ u₁ : ℕ} (hn : 1 ≤ n)
    (hu0 : u₀ = ⌈a * (n : ℝ)⌉₊) (hu1 : u₁ = ⌈b * (n : ℝ)⌉₊ - 1)
    (g : ℝ → ℝ) {Y : Polynomial F} (hYm : Y.Monic) (hYd : Y.natDegree = n)
    (hYsq : Squarefree Y) :
    letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
    ZRawType n (Set.Ico a b) g (DswLeastPrime.degType Y) =
      ∑ u' ∈ Icc u₀ u₁, g ((u' : ℝ) / (n : ℝ)) *
        ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
          (-1 : ℝ) ^ (normalizedFactors (Y / D)).card := by
  letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hb_pos : 0 < b := ha.trans hab
  have hceil_pos : 0 < ⌈b * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hmem_Ico : ∀ d : ℕ, ((d : ℝ) / (n : ℝ)) ∈ Set.Ico a b ↔ d ∈ Icc u₀ u₁ := by
    intro d
    simp only [Set.mem_Ico, mem_Icc, hu0, hu1]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : a * (n : ℝ) ≤ (d : ℝ) := (le_div_iff₀ hn_pos).mp h1
      have h2' : (d : ℝ) < b * (n : ℝ) := (div_lt_iff₀ hn_pos).mp h2
      have hd1 : ⌈a * (n : ℝ)⌉₊ ≤ d := Nat.ceil_le.mpr h1'
      have hd2 : d < ⌈b * (n : ℝ)⌉₊ := by
        by_contra hge
        push_neg at hge
        have hle : b * (n : ℝ) ≤ (d : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr hge)
        linarith
      omega
    · rintro ⟨h1, h2⟩
      have h1' : a * (n : ℝ) ≤ (d : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have hlt : d < ⌈b * (n : ℝ)⌉₊ := by omega
      have h2' : (d : ℝ) < b * (n : ℝ) := by
        by_contra hge
        push_neg at hge
        have hle : ⌈b * (n : ℝ)⌉₊ ≤ d := Nat.ceil_le.mpr hge
        omega
      exact ⟨(le_div_iff₀ hn_pos).mpr h1', (div_lt_iff₀ hn_pos).mpr h2'⟩
  have hdeg_eq : DswLeastPrime.degType Y = AsymmetricRough.factorDegreeType Y := rfl
  rw [hdeg_eq, ZRawType_factorDegreeType_eq hYm hYsq (Set.Ico a b) g]
  have hdiv_eq : ∀ u' ∈ Icc u₀ u₁,
      (squarefreeMonicDivisors Y).filter (fun D => D.natDegree = u') =
      (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u') := by
    intro u' _
    ext D
    simp only [mem_filter, mem_squarefreeMonicDivisors hYsq]
    constructor
    · rintro ⟨⟨hDm, hDdvd⟩, hDd⟩
      have hle : D.natDegree ≤ n := hYd ▸ Polynomial.natDegree_le_of_dvd hDdvd hYm.ne_zero
      exact ⟨DswLeastPrime.mem_dswUpto_iff.mpr ⟨hDm, hle⟩, hDdvd, hDd⟩
    · rintro ⟨hDu, hDdvd, hDd⟩
      exact ⟨⟨(DswLeastPrime.mem_dswUpto_iff.mp hDu).1, hDdvd⟩, hDd⟩
  calc
    _ = ∑ D ∈ (squarefreeMonicDivisors Y).filter (fun D => D.natDegree ∈ Icc u₀ u₁),
          g ((D.natDegree : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (normalizedFactors (Y / D)).card := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun D _ => ?_
        by_cases hD : ((D.natDegree : ℝ) / (n : ℝ)) ∈ Set.Ico a b
        · have hD' : D.natDegree ∈ Icc u₀ u₁ := (hmem_Ico D.natDegree).mp hD
          rw [ite_eq_left hD, ite_eq_left hD']
        · have hD' : D.natDegree ∉ Icc u₀ u₁ := mt (hmem_Ico D.natDegree).mpr hD
          rw [ite_eq_right hD, ite_eq_right hD']
    _ = ∑ u' ∈ Icc u₀ u₁,
          ∑ D ∈ (squarefreeMonicDivisors Y).filter (fun D => D.natDegree = u'),
            g ((D.natDegree : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (normalizedFactors (Y / D)).card := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Polynomial.natDegree) (t := Icc u₀ u₁)
          (fun D hD => (mem_filter.mp hD).2)]
        refine Finset.sum_congr rfl fun u' hu' => Finset.sum_congr ?_ fun _ _ => rfl
        ext D
        simp only [mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hu'⟩, h.2⟩⟩
    _ = ∑ u' ∈ Icc u₀ u₁, g ((u' : ℝ) / (n : ℝ)) *
          ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
            (-1 : ℝ) ^ (normalizedFactors (Y / D)).card := by
        refine Finset.sum_congr rfl fun u' hu' => ?_
        rw [hdiv_eq u' hu', Finset.mul_sum]
        refine Finset.sum_congr rfl fun D hD => ?_
        rw [(mem_filter.mp hD).2.2]

private lemma abs_ZRawType_le_two_pow {n : ℕ} {I : Set ℝ} {g : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ t ∈ I, |g t| ≤ M) (m : Multiset ℕ) :
    |ZRawType n I g m| ≤ M * (2 : ℝ) ^ m.card := by
  unfold ZRawType DswCubicOT.Char3ClosureAssembly.ZRaw
  calc
    |∑ s : Finset ↥(partLabels m),
        if DswCubicOT.Mark.mass (partWeight n m) s ∈ I then
          g (DswCubicOT.Mark.mass (partWeight n m) s) * DswCubicOT.Mark.mobiusSign sᶜ
        else 0|
      ≤ ∑ s : Finset ↥(partLabels m),
          |if DswCubicOT.Mark.mass (partWeight n m) s ∈ I then
            g (DswCubicOT.Mark.mass (partWeight n m) s) * DswCubicOT.Mark.mobiusSign sᶜ
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Finset ↥(partLabels m), M := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs with hs
        · rw [abs_mul, DswCubicOT.Mark.mobiusSign, abs_pow, abs_neg, abs_one, one_pow, mul_one]
          exact hg _ hs
        · rw [abs_zero]; exact hM
    _ = M * (2 : ℝ) ^ m.card := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
          card_partLabels, nsmul_eq_mul, mul_comm]
        norm_cast

private lemma empiricalPairMeasure_eq_mon {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :
    empiricalPairMeasure F κ n s h f g =
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        ∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, roughCutoff κ n < j) ∧
              (∀ j ∈ TubeSieve.shape Y, roughCutoff κ n < j)
          then f (TubeSieve.shape X) * g (TubeSieve.shape Y) else 0 := by
  have hsing : singularSeries F h = TubeSieve.sing h := by
    rw [← TubeSieve.series_eq h]
    unfold singularSeries TubeSieve.series
    refine tprod_congr fun π => ?_
    dsimp only [singularLocalFactor, polyNorm, FqtShort.orderF]
    rw [if_neg π.2.1.ne_zero, Nat.cast_pow]
  unfold empiricalPairMeasure AsymmetricRough.pairSum
  rw [hsing]
  have hq_eq : (Fintype.card F : ℝ) = FqtShort.orderF F := rfl
  rw [hq_eq]
  congr 1
  have hset : (Finset.univ : Finset (DswCubicOT.M F n)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = FqtShort.mon F n := by
    ext X
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, FqtShort.mem_mon]
    exact ⟨fun ⟨a, _, ha⟩ => by rw [← ha]; exact a.2,
      fun hX => ⟨⟨X, hX⟩, Finset.mem_univ _, rfl⟩⟩
  rw [← hset, Finset.sum_map]
  refine Finset.sum_congr rfl fun A _ => ?_
  dsimp only [Function.Embedding.coeFn_mk, DswCubicOT.affine, TubeSieve.shape,
    AsymmetricRough.factorDegreeType]
  have hrough_iff : ∀ P : Polynomial F, P.Monic → P.natDegree = n → Squarefree P →
      (P ∈ Rough F n (roughCutoff κ n) ↔
        ∀ j ∈ (normalizedFactors P).map Polynomial.natDegree, roughCutoff κ n < j) := by
    intro P hPm hPd hPsq
    rw [AsymmetricRough.mem_rough_iff_factors n (roughCutoff κ n)]
    refine ⟨fun hP j hj => ?_, fun hj => ⟨⟨hPm, hPd⟩, hPsq, fun p hp => ?_⟩⟩
    · rcases Multiset.mem_map.mp hj with ⟨p, hp, rfl⟩
      exact hP.2.2 p (Multiset.mem_toFinset.mpr hp)
    · exact hj p.natDegree (Multiset.mem_map.mpr ⟨p, Multiset.mem_toFinset.mp hp, rfl⟩)
  have hcond_iff :
      (A.1 ∈ Rough F n (roughCutoff κ n) ∧
        (Polynomial.C (s : F) * A.1 + h) ∈ Rough F n (roughCutoff κ n) ∧
        Squarefree (A.1 * (Polynomial.C (s : F) * A.1 + h))) ↔
      ((Polynomial.C (s : F) * A.1 + h).Monic ∧
        (Polynomial.C (s : F) * A.1 + h).natDegree = n ∧
        Squarefree (A.1 * (Polynomial.C (s : F) * A.1 + h)) ∧
        (∀ j ∈ (normalizedFactors A.1).map Polynomial.natDegree, roughCutoff κ n < j) ∧
        (∀ j ∈ (normalizedFactors (Polynomial.C (s : F) * A.1 + h)).map Polynomial.natDegree,
          roughCutoff κ n < j)) := by
    constructor
    · rintro ⟨hA, hY, hsq⟩
      have hAsq : Squarefree A.1 := (squarefree_mul_iff.mp hsq).2.1
      have hYsq : Squarefree (Polynomial.C (s : F) * A.1 + h) := (squarefree_mul_iff.mp hsq).2.2
      exact ⟨hY.1.1, hY.1.2, hsq, (hrough_iff A.1 A.2.1 A.2.2 hAsq).mp hA,
        (hrough_iff _ hY.1.1 hY.1.2 hYsq).mp hY⟩
    · rintro ⟨hYm, hYd, hsq, hAr, hYr⟩
      have hAsq : Squarefree A.1 := (squarefree_mul_iff.mp hsq).2.1
      have hYsq : Squarefree (Polynomial.C (s : F) * A.1 + h) := (squarefree_mul_iff.mp hsq).2.2
      exact ⟨(hrough_iff A.1 A.2.1 A.2.2 hAsq).mpr hAr,
        (hrough_iff _ hYm hYd hYsq).mpr hYr, hsq⟩
  exact if_congr hcond_iff rfl rfl

set_option maxHeartbeats 3000000 in
private lemma emp_min_prime_vanish {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    {a b d C_f α β : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1 / 2)
    (hd0 : 0 < d) (h4d : 4 * d < 1 + a) (hd2b : d + 2 * b < 1)
    (hCf : 0 < C_f) (hα : |α| ≤ 1) (hβ : |β| ≤ 1)
    (f : ℕ → Multiset ℕ → ℝ)
    (hf_bd : ∀ n m, |f n m| ≤ C_f * (2 : ℝ) ^ m.card)
    (hf_supp : ∀ (n : ℕ) (m : Multiset ℕ), 0 < n → m.sum = n → (∀ x ∈ m, d * (n : ℝ) ≤ (x : ℝ)) → f n m = 0) :
    VanishesUniformly (F := F) (fun κ n s h =>
      empiricalPairMeasure F κ n s h (f n)
        (ZRawType n (Set.Ico a b) (fun u => α * u + β))) := by
  have hp : 3 ≤ ringChar F := ringChar_ge_three h2
  letI : OddCarrier.Data (ringChar F) := DswLeastPrime.mkOddData3 F _ hp
  have ho : Odd (Fintype.card F) := TubeSieve.parity h2
  have hb_pos : 0 < b := ha.trans hab
  have hs1 : 0 < TubeSieve.sing (1 : Polynomial F) := TubeSieve.sing_pos ho one_ne_zero
  let g : ℝ → ℝ := fun u => α * u + β
  have hg_bd : ∀ u ∈ Set.Ico a b, |g u| ≤ 2 := fun u hu => by
    have h1 : |α * u| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (ha.le.trans hu.1)]
      have : u ≤ 1 := hu.2.le.trans (by linarith)
      nlinarith [abs_nonneg α]
    exact (abs_add_le (α * u) β).trans (by linarith)
  intro ε hε
  obtain ⟨k_tail, hk_tail, htail_main⟩ :=
    OddtwinEightTail.high_omega_tail_vanish (F := F) ho (by positivity : 0 ≤ 2 * C_f)
      (f := f) (g := fun n m => (1 / 2 : ℝ) * ZRawType n (Set.Ico a b) g m)
      (fun n m => (hf_bd n m).trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m.card]))
      (fun n m => by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have h1 : |ZRawType n (Set.Ico a b) g m| ≤ 2 * (2 : ℝ) ^ m.card :=
          abs_ZRawType_le_two_pow (by norm_num : (0 : ℝ) ≤ 2) hg_bd m
        linarith)
      (by positivity : 0 < ε / 4)
  let ε_b : ℝ := (ε / 2) * TubeSieve.sing (1 : Polynomial F) / (3 * C_f)
  have hε_b : 0 < ε_b := by unfold ε_b; positivity
  obtain ⟨k_body, hk_body, hbody_main⟩ :=
    EightSecondSubband.target_real_subband_bound_96 d a b ε_b hd0 ha hab hb h4d hd2b hε_b
  let k : ℝ := min (min k_tail (k_body / 2)) (1 / 10)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_tail : κ ≤ k_tail := hκk.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_body : κ < k_body := by
    have h1 : κ ≤ k_body / 2 := hκk.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hκ10 : κ ≤ 1 / 10 := hκk.trans (min_le_right _ _)
  obtain ⟨N_body, hN_body⟩ := hbody_main κ hκ0 hκ_body
  obtain ⟨N_ab, hN_ab⟩ := exists_nat_gt (2 / (b - a))
  filter_upwards [htail_main κ hκ0 hκ_tail, Filter.eventually_ge_atTop (max N_body 100),
    Filter.eventually_ge_atTop N_ab] with n htail_n hn hn_ab
  have hn_body : N_body ≤ n := (le_max_left _ _).trans hn
  have hn100 : 100 ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hy_cut : roughCutoff κ n = ⌊κ * (n : ℝ)⌋₊ :=
    roughCutoff_eq_floor (by linarith) hn1
  set y0 : ℕ := ⌊κ * (n : ℝ)⌋₊
  intro s h hgood
  obtain ⟨hh0, hh_degLT⟩ := hgood
  have hsh : 0 < TubeSieve.sing h := TubeSieve.sing_pos ho hh0
  have hq_pos : 0 < FqtShort.orderF F := FqtShort.order_pos
  have hpre_nn : 0 ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) := by positivity
  rw [empiricalPairMeasure_eq_mon κ n s h (f n) (ZRawType n (Set.Ico a b) g), hy_cut]
  let M_cut : ℝ := C_f * (κ⁻¹ ^ 12) ^ 8
  have hM_pos : 0 < M_cut := by unfold M_cut; positivity
  let f_norm : Multiset ℕ → ℝ := fun m =>
    if (2 : ℝ) ^ m.card ≤ (κ⁻¹ ^ 12) ^ 8 then f n m / M_cut else 0
  have hf_norm : ∀ m, |f_norm m| ≤ 1 := fun m => by
    dsimp only [f_norm]
    split_ifs with hle
    · rw [abs_div, abs_of_pos hM_pos]
      refine div_le_one_of_le₀ ?_ hM_pos.le
      exact (hf_bd n m).trans (by
        unfold M_cut
        exact mul_le_mul_of_nonneg_left hle hCf.le)
    · norm_num
  let bodySum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
      then (M_cut * f_norm (TubeSieve.shape X)) *
            ZRawType n (Set.Ico a b) g (TubeSieve.shape Y)
      else 0
  let tailSum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j) ∧
          (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card
      then f n (TubeSieve.shape X) * ZRawType n (Set.Ico a b) g (TubeSieve.shape Y)
      else 0
  have hdecomp :
      (∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
        then f n (TubeSieve.shape X) * ZRawType n (Set.Ico a b) g (TubeSieve.shape Y)
        else 0) = bodySum + tailSum := by
    dsimp only [bodySum, tailSum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hcond : (Polynomial.C (s : F) * X + h).Monic ∧
        (Polynomial.C (s : F) * X + h).natDegree = n ∧
        Squarefree (X * (Polynomial.C (s : F) * X + h)) ∧
        (∀ j ∈ TubeSieve.shape X, y0 < j) ∧
        (∀ j ∈ TubeSieve.shape (Polynomial.C (s : F) * X + h), y0 < j)
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      by_cases hle : (2 : ℝ) ^ (TubeSieve.shape X).card ≤ (κ⁻¹ ^ 12) ^ 8
      · have hnot : ¬ (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card := not_lt.mpr hle
        rw [ite_eq_right (fun hc => hnot hc.2.2.2.2.2), add_zero]
        dsimp only [f_norm]
        rw [ite_eq_left hle, mul_div_cancel₀ _ hM_pos.ne']
      · have hgt : (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card := lt_of_not_ge hle
        rw [ite_eq_left ⟨hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2, hgt⟩]
        dsimp only [f_norm]
        rw [ite_eq_right hle, mul_zero, zero_mul, zero_add]
    · rw [ite_eq_right hcond, ite_eq_right hcond,
        ite_eq_right (fun hc => hcond ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩), add_zero]
  have htail_le :
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |tailSum| ≤ ε / 2 := by
    have h1 : |tailSum| ≤ 2 * ∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, TubeSieve.cutoff κ n < j) ∧
            (∀ j ∈ TubeSieve.shape Y, TubeSieve.cutoff κ n < j) ∧
            (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card
        then |f n (TubeSieve.shape X) *
              ((1 / 2 : ℝ) * ZRawType n (Set.Ico a b) g (TubeSieve.shape Y))|
        else 0 := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
      dsimp only
      have hcut_eq : TubeSieve.cutoff κ n = y0 := hy_cut
      rw [hcut_eq]
      split_ifs
      · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring_nf; rfl
      · simp
    have h2 := htail_n s h hh0
    calc
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |tailSum|
        ≤ 2 * ((n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * _) := by
            have := mul_le_mul_of_nonneg_left h1 hpre_nn; linarith
      _ ≤ 2 * (ε / 4) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = ε / 2 := by ring
  set u₀ : ℕ := ⌈a * (n : ℝ)⌉₊
  set u₁ : ℕ := ⌈b * (n : ℝ)⌉₊ - 1
  have hu0_le_u1 : u₀ ≤ u₁ := by
    have h1 : 2 / (b - a) < (n : ℝ) := hN_ab.trans_le (Nat.cast_le.mpr hn_ab)
    have h2 := (div_lt_iff₀ (sub_pos.mpr hab)).mp h1
    have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ a * (n : ℝ))
    have h4 := Nat.le_ceil (b * (n : ℝ))
    have h5 : (u₀ : ℝ) < (⌈b * (n : ℝ)⌉₊ : ℝ) := by dsimp only [u₀]; linarith only [h2, h3, h4]
    have h6 : u₀ < ⌈b * (n : ℝ)⌉₊ := by exact_mod_cast h5
    omega
  have hu0_ge : a ≤ (u₀ : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (Nat.le_ceil _)
  have hu1_le : (u₁ : ℝ) / (n : ℝ) ≤ b := by
    rw [div_le_iff₀ hn_pos]
    have hceil : 0 < ⌈b * (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ b * (n : ℝ))
    rw [show u₁ = ⌈b * (n : ℝ)⌉₊ - 1 from rfl, Nat.cast_sub hceil, Nat.cast_one]
    linarith only [h1]
  have hh_vec : h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ OddGoldbach.vectors n :=
    OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh_degLT)
  let slice : ℕ → ℝ := fun u' =>
    ∑ X ∈ OddGoldbach.monics n,
      let Y := DswLeastPrime.dswG (s : F) h X
      if DswCartierPellet.dswRough y0 (X * Y) ∧
          (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
      then f_norm (DswLeastPrime.degType X) *
            ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
              (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (Y / D)).card
      else 0
  have hbody_eq_abel :
      bodySum = M_cut * ∑ u' ∈ Finset.Icc u₀ u₁, (α * ((u' : ℝ) / (n : ℝ)) + β) * slice u' := by
    have h1 : bodySum = M_cut * ∑ X ∈ OddGoldbach.monics n,
        let Y := DswLeastPrime.dswG (s : F) h X
        if DswCartierPellet.dswRough y0 (X * Y) ∧
            (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
        then f_norm (DswLeastPrime.degType X) *
              ZRawType n (Set.Ico a b) g (DswLeastPrime.degType Y)
        else 0 := by
      dsimp only [bodySum]
      rw [← EightSecondProof.monics_eq_mon hp n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X hX => ?_
      have hXm : X.Monic := (OddGoldbach.mem_monics.mp hX).1
      have hXd : X.natDegree = n := (OddGoldbach.mem_monics.mp hX).2
      have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
      have hrough_iff := EightSecondProof.dswRough_iff_rough_shape hp (y := y0) (n := n) hXm hGmon.1
      dsimp only [DswLeastPrime.dswG, DswLeastPrime.degType, TubeSieve.shape] at hGmon hrough_iff ⊢
      by_cases hr : DswCartierPellet.dswRough y0 (X * (Polynomial.C (s : F) * X + h))
      · trans M_cut * f_norm ((normalizedFactors X).map Polynomial.natDegree) *
          ZRawType n (Set.Ico a b) g
            ((normalizedFactors (Polynomial.C (s : F) * X + h)).map Polynomial.natDegree)
        · apply @ite_eq_left
          exact ⟨hGmon.1, hGmon.2, hrough_iff.mp hr⟩
        by_cases hex : ∃ j ∈ (normalizedFactors X).map Polynomial.natDegree,
            (j : ℝ) < d * (n : ℝ)
        · simp only [hr, hex, and_self, ↓reduceIte]
          exact mul_assoc _ _ _
        · simp only [hex, and_false, ↓reduceIte, mul_zero]
          have hno : ∀ j ∈ (normalizedFactors X).map Polynomial.natDegree,
              d * (n : ℝ) ≤ (j : ℝ) := fun j hj =>
            le_of_not_gt fun hlt => hex ⟨j, hj, hlt⟩
          have hXsq : Squarefree X := (squarefree_mul_iff.mp hr.1).2.1
          have hXrough : X ∈ Rough F n y0 := by
            rw [AsymmetricRough.mem_rough_iff_factors n y0]
            refine ⟨⟨hXm, hXd⟩, hXsq, fun p hp => ?_⟩
            exact (hrough_iff.mp hr).2.1 p.natDegree
              (Multiset.mem_map.mpr ⟨p, Multiset.mem_toFinset.mp hp, rfl⟩)
          have hXsum : ((normalizedFactors X).map Polynomial.natDegree).sum = n :=
            factorDegreeType_sum_of_rough hXrough
          have hf0 : f_norm ((normalizedFactors X).map Polynomial.natDegree) = 0 := by
            dsimp only [f_norm]
            split_ifs
            · rw [hf_supp n _ hn1 hXsum hno, zero_div]
            · rfl
          simp only [hf0, mul_zero, zero_mul]
      · have hncond : ¬ (DswCartierPellet.dswRough y0 (X * (Polynomial.C (s : F) * X + h)) ∧
            ∃ j ∈ (normalizedFactors X).map Polynomial.natDegree, (j : ℝ) < d * (n : ℝ)) :=
          fun hc => hr hc.1
        simp only [hncond, ↓reduceIte, mul_zero]
        apply @ite_eq_right
        exact fun hc => hr (hrough_iff.mpr hc.2.2)
    rw [h1]
    congr 1
    have hinner : ∀ X ∈ OddGoldbach.monics n,
        (let Y := DswLeastPrime.dswG (s : F) h X
         if DswCartierPellet.dswRough y0 (X * Y) ∧
             (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
         then f_norm (DswLeastPrime.degType X) *
               ZRawType n (Set.Ico a b) g (DswLeastPrime.degType Y)
         else 0) =
        ∑ u' ∈ Finset.Icc u₀ u₁, (α * ((u' : ℝ) / (n : ℝ)) + β) *
          (let Y := DswLeastPrime.dswG (s : F) h X
           if DswCartierPellet.dswRough y0 (X * Y) ∧
               (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
           then f_norm (DswLeastPrime.degType X) *
                 ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
                   (-1 : ℝ) ^ (normalizedFactors (Y / D)).card
           else 0) := by
      intro X hX
      dsimp only
      by_cases hcond : DswCartierPellet.dswRough y0 (X * DswLeastPrime.dswG (s : F) h X) ∧
          (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
      · rw [ite_eq_left hcond]
        have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
        have hYsq : Squarefree (DswLeastPrime.dswG (s : F) h X) :=
          (squarefree_mul_iff.mp hcond.1.1).2.2
        have hZ_sl := ZRawType_eq_sum_slices hp ha hab hb hn1 rfl rfl g hGmon.1 hGmon.2 hYsq
        rw [hZ_sl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [ite_eq_left hcond]
        dsimp only [g]; ring
      · rw [ite_eq_right hcond]
        symm
        exact Finset.sum_eq_zero fun u' _ => by rw [ite_eq_right hcond, mul_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    dsimp only [slice]
    rw [Finset.mul_sum]
  have hprefix_eq : ∀ m ∈ Finset.Icc u₀ u₁,
      (∑ u' ∈ Finset.Icc u₀ m, slice u') =
      DswLeastPrime.targetRealSum d ((u₀ : ℝ) / (n : ℝ)) ((m : ℝ) / (n : ℝ))
        y0 n (s : F) h f_norm := by
    intro m hm
    have hm_le : (m : ℝ) ≤ b * (n : ℝ) := by
      have h1 : (m : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
      have h2 := (div_le_iff₀ hn_pos).mp hu1_le
      linarith
    dsimp only [slice, DswLeastPrime.targetRealSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    by_cases hcond : DswCartierPellet.dswRough y0 (X * DswLeastPrime.dswG (s : F) h X) ∧
        (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
    · simp only [ite_eq_left hcond, ← Finset.mul_sum]
      congr 1
      exact (EightSecondProof.Z_real_eq_sum_slices hp hb hn1 hm_le _).symm
    · simp only [ite_eq_right hcond, Finset.sum_const_zero]
  have hprefix_bound : ∀ m ∈ Finset.Icc u₀ u₁,
      |∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
      (ε_b * (κ ^ 12) ^ 8) * (OddCarrier.𝓺 : ℝ) ^ n *
        (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h := by
    intro m hm
    rw [hprefix_eq m hm]
    have hm_U : (m : ℝ) / (n : ℝ) ≤ b :=
      (div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hn_pos.le).trans hu1_le
    exact hN_body n hn_body (s : F) s.ne_zero h hh0 hh_vec f_norm hf_norm
      ((u₀ : ℝ) / (n : ℝ)) ((m : ℝ) / (n : ℝ)) hu0_ge hm_U
  set B_val : ℝ := (ε_b * (κ ^ 12) ^ 8) * (OddCarrier.𝓺 : ℝ) ^ n *
    (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h
  have hB_nn : 0 ≤ B_val := by
    have ha' := (OddGoldbach.avoid_positive y0 h).le
    unfold B_val; positivity
  have hbody_abs : |bodySum| ≤ (3 * M_cut) * B_val := by
    rw [hbody_eq_abel, abel_sum_affine α β slice n u₀ u₁ hu0_le_u1,
      abs_mul, abs_of_pos hM_pos, show (3 * M_cut) * B_val = M_cut * (3 * B_val) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
    have htri := abs_sub ((α * ((u₁ : ℝ) / (n : ℝ)) + β) * ∑ u' ∈ Finset.Icc u₀ u₁, slice u')
      ((α / (n : ℝ)) * ∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u')
    have h1 : |(α * ((u₁ : ℝ) / (n : ℝ)) + β) * ∑ u' ∈ Finset.Icc u₀ u₁, slice u'| ≤
        2 * B_val := by
      rw [abs_mul]
      have hbound : |α * ((u₁ : ℝ) / (n : ℝ)) + β| ≤ 2 := by
        have hnon : 0 ≤ (u₁ : ℝ) / (n : ℝ) := by positivity
        have hle1 : (u₁ : ℝ) / (n : ℝ) ≤ 1 := hu1_le.trans (by linarith)
        have hαu : |α * ((u₁ : ℝ) / (n : ℝ))| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hnon]; nlinarith [abs_nonneg α]
        exact (abs_add_le _ _).trans (by linarith)
      exact mul_le_mul hbound (hprefix_bound u₁ (Finset.mem_Icc.mpr ⟨hu0_le_u1, le_rfl⟩))
        (abs_nonneg _) (by norm_num)
    have h2 : |(α / (n : ℝ)) * ∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
        1 * B_val := by
      rw [abs_mul, abs_div, abs_of_pos hn_pos]
      have hs : |∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
          ((u₁ - u₀ : ℕ) : ℝ) * B_val := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun m hm => hprefix_bound m (Finset.Ico_subset_Icc_self hm)).trans ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hle' : ((u₁ - u₀ : ℕ) : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast Nat.sub_le u₁ u₀
      have hdiv : ((u₁ - u₀ : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
        (div_le_div_of_nonneg_right hle' hn_pos.le).trans (hu1_le.trans (by linarith))
      calc
        |α| / (n : ℝ) * |∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'|
          ≤ (1 / (n : ℝ)) * (((u₁ - u₀ : ℕ) : ℝ) * B_val) :=
              mul_le_mul (div_le_div_of_nonneg_right hα hn_pos.le) hs (abs_nonneg _) (by positivity)
        _ = ((u₁ - u₀ : ℕ) : ℝ) / (n : ℝ) * B_val := by ring
        _ ≤ 1 * B_val := mul_le_mul_of_nonneg_right hdiv hB_nn
    linarith only [htri, h1, h2]
  have hbody_le :
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum| ≤ ε / 2 := by
    have hav := EightSecondProof.avoid_le_sing_ratio hp ho hh0 y0
    have hq_eq : (OddCarrier.𝓺 : ℝ) = FqtShort.orderF F := rfl
    have hMB : (3 * M_cut) * B_val =
        (3 * C_f * ε_b) * FqtShort.orderF F ^ n *
          (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by
      unfold M_cut B_val
      rw [hq_eq]
      have hkinv : (κ⁻¹ ^ 12) ^ 8 * (κ ^ 12) ^ 8 = 1 := by
        rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ hκ0.ne', one_pow, one_pow]
      calc
        3 * (C_f * (κ⁻¹ ^ 12) ^ 8) *
            (ε_b * (κ ^ 12) ^ 8 * FqtShort.orderF F ^ n *
              (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h)
          = (3 * C_f * ε_b) * ((κ⁻¹ ^ 12) ^ 8 * (κ ^ 12) ^ 8) * FqtShort.orderF F ^ n *
              (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by ring
        _ = (3 * C_f * ε_b) * FqtShort.orderF F ^ n *
              (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by rw [hkinv, mul_one]
    calc
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum|
        ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * ((3 * M_cut) * B_val) :=
            mul_le_mul_of_nonneg_left hbody_abs hpre_nn
      _ = (3 * C_f * ε_b) * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / TubeSieve.sing h := by
            rw [hMB]
            have hqne : FqtShort.orderF F ^ n ≠ 0 := pow_ne_zero _ hq_pos.ne'
            field_simp
      _ ≤ (3 * C_f * ε_b) * (TubeSieve.sing h / TubeSieve.sing (1 : Polynomial F)) /
            TubeSieve.sing h := by gcongr
      _ = ε / 2 := by
            unfold ε_b
            have hne1 : TubeSieve.sing (1 : Polynomial F) ≠ 0 := hs1.ne'
            have hneh : TubeSieve.sing h ≠ 0 := hsh.ne'
            field_simp [hne1, hneh, hCf.ne']
  rw [hdecomp, abs_mul, abs_of_nonneg hpre_nn]
  have htri := abs_add_le bodySum tailSum
  have hsplit := mul_le_mul_of_nonneg_left htri hpre_nn
  rw [mul_add] at hsplit
  linarith only [hsplit, hbody_le, htail_le]

set_option maxHeartbeats 1200000 in
private lemma unsigned_model_mul_Z_vanish {F : Type} [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F)
    {c M_φ : ℝ} (hc0 : 0 ≤ c) (hc_half : c < 1 / 2)
    (hMφ : 0 ≤ M_φ) (φ : ℝ → ℝ) (hφ : ∀ t, |φ t| ≤ M_φ)
    {a b : ℝ} (hb : b < 1 / 2) (g : ℝ → ℝ) (hg : ∀ t ∈ Set.Ico a b, |g t| ≤ 2) :
    VanishesUniformly (F := F) (fun κ n _ _ =>
      modelMeasure κ n (unsignedMarkType n c φ) *
        modelMeasure κ n (ZRawType n (Set.Ico a b) g)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqpos : 0 < q := by linarith
  have hsq_gt1 : 1 < Real.sqrt q := by
    have h1 : (1 : ℝ) ^ 2 < q := by norm_num; linarith
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    rwa [Real.sqrt_sq zero_le_one] at h2
  have hg1 : ∀ t ∈ Set.Ico a b, |(1 / 2 : ℝ) * g t| ≤ 1 := fun t ht => by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [hg t ht]
  have hI_hi : ∀ t ∈ Set.Ico a b, t ≤ 1 - (1 / 2 : ℝ) := fun t ht => by linarith [ht.2]
  obtain ⟨CJ, hCJ_pos, κJ, hκJ_pos, hmodJ⟩ :=
    abs_modelMeasure_ZRawType_le (ζ := 1 / 2) (by norm_num) (Set.Ico a b)
      (fun t => (1 / 2 : ℝ) * g t) hI_hi hg1 3
  let C_U : ℝ := 3 * Real.exp (2 * q) * (1 + (3 : ℝ) ^ 11 / (4 : ℝ) ^ 8) * M_φ + 1
  have hCU_pos : 0 < C_U := by unfold C_U; positivity
  intro ε hε
  let κ₀ : ℝ := min (min κJ ((1 / 2 - c) / 40)) (min (1 / 2) (ε / (2 * C_U * CJ)))
  have hκ₀_pos : 0 < κ₀ := by
    have h1 : 0 < (1 / 2 - c) / 40 := by linarith
    have h2 : 0 < ε / (2 * C_U * CJ) := by positivity
    exact lt_min (lt_min hκJ_pos h1) (lt_min (by norm_num) h2)
  refine ⟨κ₀, hκ₀_pos, fun κ hκ0 hκle => ?_⟩
  have hκ_J : κ ≤ κJ := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_room : κ ≤ (1 / 2 - c) / 40 := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_half : κ ≤ 1 / 2 := hκle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_ε : κ ≤ ε / (2 * C_U * CJ) := hκle.trans ((min_le_right _ _).trans (min_le_right _ _))
  let R : ℕ := Nat.floor (1 / κ)
  have hdec1 := eventually_poly_div_rpow_le hsq_gt1 hκ0 (C := q + 2) (by positivity)
    (by positivity : (0 : ℝ) < min 1 (κ ^ 2 / (6 * (M_φ + 1) * ((R : ℝ) + 1)))) 2
  have hdec2 := eventually_poly_div_rpow_le (show (1 : ℝ) < q by linarith) hκ0
    (C := M_φ * (2 : ℝ) ^ R) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) 2
  filter_upwards [hmodJ κ hκ0 hκ_J, hdec1, hdec2, Filter.eventually_ge_atTop 2] with n hJ hd1 hd2 hn2
  have hn1 : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hy_eq : roughCutoff κ n = Nat.floor (κ * (n : ℝ)) :=
    roughCutoff_eq_floor (by linarith) hn1
  have hroom : Nat.floor (c * (n : ℝ)) + (4 * 8 + 6) * roughCutoff κ n ≤ n := by
    have h1 : (Nat.floor (c * (n : ℝ)) : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : (roughCutoff κ n : ℝ) ≤ κ * (n : ℝ) := by
      rw [hy_eq]; exact Nat.floor_le (by positivity)
    have h3 : c * (n : ℝ) + 38 * (κ * (n : ℝ)) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast (show ((Nat.floor (c * (n : ℝ)) + (4 * 8 + 6) * roughCutoff κ n : ℕ) : ℝ) ≤
      (n : ℝ) by push_cast; linarith)
  have hsq_pow : (Real.sqrt q) ^ (κ * (n : ℝ)) ≤ (Real.sqrt q) ^ (roughCutoff κ n + 1) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hsq_gt1.le ?_
    rw [hy_eq, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hq_pow : q ^ (κ * (n : ℝ)) ≤ q ^ (roughCutoff κ n + 1) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    rw [hy_eq, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hδ_le : (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1) ≤
      min 1 (κ ^ 2 / (6 * (M_φ + 1) * ((R : ℝ) + 1))) := by
    have hnum : q + 2 * (n : ℝ) ^ 2 ≤ (q + 2) * (n : ℝ) ^ 2 := by
      have hn1' : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      nlinarith
    have hden_pos : 0 < (Real.sqrt q) ^ (κ * (n : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    calc
      (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1)
        ≤ ((q + 2) * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (κ * (n : ℝ)) :=
            div_le_div₀ (by positivity) hnum hden_pos hsq_pow
      _ = (q + 2) * ((n : ℝ) ^ 2 / (Real.sqrt q) ^ (κ * (n : ℝ))) := by ring
      _ ≤ min 1 (κ ^ 2 / (6 * (M_φ + 1) * ((R : ℝ) + 1))) := hd1
  have hδ1 : (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1) ≤ 1 :=
    hδ_le.trans (min_le_left _ _)
  have hsub := abs_modelMeasure_unsignedMark_sub_M1_le hq hκ0 (by linarith) hn1 (le_refl 8)
    hc0 (by linarith) hMφ hφ hroom hδ1
  have hM1 := abs_unsignedMarkM1_le hq hκ0 (by linarith) hn1 hc0 (by linarith) hMφ hφ
  have hterm2 : (3 * M_φ / κ ^ 2) * ((R : ℝ) *
      ((q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1))) ≤ 1 / 2 := by
    have h1 : (q + 2 * (n : ℝ) ^ 2) / (Real.sqrt q) ^ (roughCutoff κ n + 1) ≤
        κ ^ 2 / (6 * (M_φ + 1) * ((R : ℝ) + 1)) := hδ_le.trans (min_le_right _ _)
    have h2 : (3 * M_φ / κ ^ 2) * ((R : ℝ) * (κ ^ 2 / (6 * (M_φ + 1) * ((R : ℝ) + 1)))) ≤ 1 / 2 := by
      have hR1 : (R : ℝ) ≤ (R : ℝ) + 1 := by linarith
      have hM1' : M_φ ≤ M_φ + 1 := by linarith
      have hκ2 : κ ^ 2 ≠ 0 := (pow_pos hκ0 2).ne'
      have hden : (0 : ℝ) < 6 * (M_φ + 1) * ((R : ℝ) + 1) := by positivity
      calc
        (3 * M_φ / κ ^ 2) * ((R : ℝ) * (κ ^ 2 / (6 * (M_φ + 1) * ((R : ℝ) + 1))))
          = (3 * M_φ * (R : ℝ)) / (6 * (M_φ + 1) * ((R : ℝ) + 1)) := by field_simp [hκ2]
        _ ≤ (3 * (M_φ + 1) * ((R : ℝ) + 1)) / (6 * (M_φ + 1) * ((R : ℝ) + 1)) := by
            gcongr
        _ = 1 / 2 := by field_simp [hden.ne']; ring
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg R))
      (by positivity)).trans h2
  have hterm3 : M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1) ≤ 1 / 2 := by
    have hden_pos : 0 < q ^ (κ * (n : ℝ)) := Real.rpow_pos_of_pos hqpos _
    calc
      M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (roughCutoff κ n + 1)
        ≤ M_φ * (2 : ℝ) ^ R * (n : ℝ) ^ 2 / q ^ (κ * (n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hq_pow
      _ = M_φ * (2 : ℝ) ^ R * ((n : ℝ) ^ 2 / q ^ (κ * (n : ℝ))) := by ring
      _ ≤ 1 / 2 := hd2
  have hU_bd : |modelMeasure κ n (unsignedMarkType n c φ)| ≤ C_U / κ ^ 2 := by
    have h1 : |modelMeasure κ n (unsignedMarkType n c φ)| ≤
        |unsignedMarkM1 F κ n c φ| +
          |modelMeasure κ n (unsignedMarkType n c φ) - unsignedMarkM1 F κ n c φ| := by
      have htri := abs_add_le (unsignedMarkM1 F κ n c φ)
        (modelMeasure κ n (unsignedMarkType n c φ) - unsignedMarkM1 F κ n c φ)
      simpa only [add_sub_cancel] using htri
    have hκ2_le1 : 1 ≤ 1 / κ ^ 2 := by
      rw [le_div_iff₀ (pow_pos hκ0 2), one_mul]
      nlinarith
    have h2 : (3 * Real.exp (2 * q) / κ ^ 2) * M_φ +
        (3 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ 8) + 1 ≤
        C_U / κ ^ 2 := by
      unfold C_U
      rw [add_div]
      have h3 : (3 * Real.exp (2 * q) / κ ^ 2) * M_φ +
          (3 * Real.exp (2 * q) / κ ^ 2) * M_φ * ((3 : ℝ) ^ 11 / (4 : ℝ) ^ 8) =
          3 * Real.exp (2 * q) * (1 + (3 : ℝ) ^ 11 / (4 : ℝ) ^ 8) * M_φ / κ ^ 2 := by ring
      linarith
    dsimp only at hsub
    linarith only [h1, hM1, hsub, hterm2, hterm3, h2]
  have hJ_bd : |modelMeasure κ n (ZRawType n (Set.Ico a b) g)| ≤ 2 * CJ * κ ^ 3 := by
    have hscale : ZRawType n (Set.Ico a b) g =
        fun m => 2 * ZRawType n (Set.Ico a b) (fun t => (1 / 2 : ℝ) * g t) m := by
      funext m
      unfold ZRawType DswCubicOT.Char3ClosureAssembly.ZRaw
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    rw [hscale, modelMeasure_const_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  intro _ _ _
  rw [abs_mul]
  calc
    |modelMeasure κ n (unsignedMarkType n c φ)| *
        |modelMeasure κ n (ZRawType n (Set.Ico a b) g)|
      ≤ (C_U / κ ^ 2) * (2 * CJ * κ ^ 3) :=
          mul_le_mul hU_bd hJ_bd (abs_nonneg _) (by positivity)
    _ = 2 * C_U * CJ * κ := by field_simp [hκ0.ne']
    _ ≤ 2 * C_U * CJ * (ε / (2 * C_U * CJ)) :=
          mul_le_mul_of_nonneg_left hκ_ε (by positivity)
    _ = ε := by field_simp [hCU_pos.ne', hCJ_pos.ne']

private lemma elem_peel_zero_of_all_ge {n i : ℕ} (hn : 0 < n) (hi0 : 0 < i) (hi : i < 3420)
    {d : ℝ} (h4d : 1 < 4 * d) (ha2d : 1 < (i : ℝ) / 7200 + 2 * d)
    (f : ℝ → ℝ) (m : Multiset ℕ) (hsum : m.sum = n)
    (hall : ∀ p ∈ m, d * (n : ℝ) ≤ (p : ℝ)) :
    ZRawType n (Set.Ico ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200)) f m -
      unsignedMarkType n (19 / 40)
        (fun t => if t ∈ Set.Ico ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200) then f t else 0) m = 0 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hU_eq : unsignedMarkType n (19 / 40)
      (fun t => if t ∈ Set.Ico ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200) then f t else 0) m =
      ∑ s : Finset ↥(partLabels m),
        if DswCubicOT.Mark.mass (partWeight n m) s ∈
            Set.Ico ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200) then
          DswCubicOT.Mark.mobiusSign s * f (DswCubicOT.Mark.mass (partWeight n m) s)
        else 0 := by
    unfold unsignedMarkType
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hm : DswCubicOT.Mark.mass (partWeight n m) s ∈
        Set.Ico ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200)
    · have hle : DswCubicOT.Mark.mass (partWeight n m) s ≤ 19 / 40 := by
        have hi' : (i : ℝ) + 1 ≤ 3420 := by exact_mod_cast hi
        have h2 : (((i : ℝ) + 1) / 7200) ≤ 19 / 40 := by linarith
        exact hm.2.le.trans h2
      simp only [hm, hle, ↓reduceIte]
    · simp only [hm, ↓reduceIte, mul_zero, ite_self]
  have hdiff : ZRawType n (Set.Ico ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200)) f m -
      unsignedMarkType n (19 / 40)
        (fun t => if t ∈ Set.Ico ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200) then f t else 0) m =
      ((-1 : ℝ) ^ m.card - 1) *
        unsignedMarkType n (19 / 40)
          (fun t => if t ∈ Set.Ico ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200) then f t else 0) m := by
    rw [hU_eq]
    unfold ZRawType DswCubicOT.Char3ClosureAssembly.ZRaw
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · have hcard : sᶜ.card + s.card = m.card := by
        rw [Finset.card_compl_add_card, Fintype.card_coe, card_partLabels]
      have hsign : DswCubicOT.Mark.mobiusSign sᶜ = (-1 : ℝ) ^ m.card * DswCubicOT.Mark.mobiusSign s := by
        unfold DswCubicOT.Mark.mobiusSign
        have h1 : (-1 : ℝ) ^ sᶜ.card * (-1 : ℝ) ^ s.card = (-1 : ℝ) ^ m.card := by
          rw [← pow_add, hcard]
        have h2 : (-1 : ℝ) ^ s.card * (-1 : ℝ) ^ s.card = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℝ) ^ sᶜ.card = (-1 : ℝ) ^ sᶜ.card * ((-1 : ℝ) ^ s.card * (-1 : ℝ) ^ s.card) := by
            rw [h2, mul_one]
          _ = ((-1 : ℝ) ^ sᶜ.card * (-1 : ℝ) ^ s.card) * (-1 : ℝ) ^ s.card := by ring
          _ = (-1 : ℝ) ^ m.card * (-1 : ℝ) ^ s.card := by rw [h1]
      rw [hsign]; ring
    · ring
  rw [hdiff]
  rcases Nat.even_or_odd m.card with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hpow : (-1 : ℝ) ^ m.card = 1 := by
      rw [hr, ← two_mul, pow_mul]; norm_num
    rw [hpow, sub_self, zero_mul]
  · have hsum_ge : (m.card : ℝ) * (d * (n : ℝ)) ≤ (n : ℝ) := by
      have haux : ∀ (s : Multiset ℕ), (∀ p ∈ s, d * (n : ℝ) ≤ (p : ℝ)) →
          (s.card : ℝ) * (d * (n : ℝ)) ≤ (s.sum : ℝ) := by
        intro s
        induction s using Multiset.induction with
        | empty => intro _; simp
        | cons a s ih =>
          intro hs
          have ha_ge : d * (n : ℝ) ≤ (a : ℝ) := hs a (Multiset.mem_cons_self a s)
          have hs_ge := ih fun p hp => hs p (Multiset.mem_cons_of_mem hp)
          rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.sum_cons, Nat.cast_add]
          linarith
      have h1 := haux m hall
      rwa [hsum] at h1
    have hlt4 : m.card < 4 := by
      by_contra hge
      push_neg at hge
      have h4 : (4 : ℝ) ≤ (m.card : ℝ) := by exact_mod_cast hge
      have : (4 * d) * (n : ℝ) ≤ (n : ℝ) := by nlinarith
      nlinarith
    have hU0 : unsignedMarkType n (19 / 40)
        (fun t => if t ∈ Set.Ico ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200) then f t else 0) m = 0 := by
      rw [hU_eq]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [ite_eq_right]
      intro hmem
      have hwt_ge : ∀ x : ↥(partLabels m), d ≤ partWeight n m x := fun x => by
        have hx : x.1.1 ∈ m := (mem_partLabels.mp x.2).1
        unfold partWeight
        exact (le_div_iff₀ hnpos).mpr (hall x.1.1 hx)
      have hmass_ge : (s.card : ℝ) * d ≤ DswCubicOT.Mark.mass (partWeight n m) s := by
        unfold DswCubicOT.Mark.mass
        calc
          (s.card : ℝ) * d = ∑ _x ∈ s, d := by simp [nsmul_eq_mul]
          _ ≤ ∑ x ∈ s, partWeight n m x := Finset.sum_le_sum fun x _ => hwt_ge x
      have hcompl_ge : (sᶜ.card : ℝ) * d ≤ DswCubicOT.Mark.mass (partWeight n m) sᶜ := by
        unfold DswCubicOT.Mark.mass
        calc
          (sᶜ.card : ℝ) * d = ∑ _x ∈ sᶜ, d := by simp [nsmul_eq_mul]
          _ ≤ ∑ x ∈ sᶜ, partWeight n m x := Finset.sum_le_sum fun x _ => hwt_ge x
      have htotal : DswCubicOT.Mark.mass (partWeight n m) s +
          DswCubicOT.Mark.mass (partWeight n m) sᶜ = 1 := by
        unfold DswCubicOT.Mark.mass
        rw [Finset.sum_add_sum_compl]
        have htot : (∑ x : ↥(partLabels m), partWeight n m x) = 1 := by
          unfold partWeight
          rw [Finset.univ_eq_attach, Finset.sum_attach (partLabels m) (fun x => (x.1 : ℝ) / (n : ℝ)),
            ← Finset.sum_div]
          have hdisj : (m.toFinset : Set ℕ).PairwiseDisjoint
              (fun d => (Finset.range (m.count d)).image fun j => (d, j)) := by
            intro d₁ _ d₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).1.symm
          have hnum : (∑ x ∈ partLabels m, (x.1 : ℝ)) = (n : ℝ) := by
            unfold partLabels
            rw [Finset.sum_biUnion hdisj]
            have h1 : ∀ d ∈ m.toFinset,
                (∑ x ∈ (Finset.range (m.count d)).image (fun j => (d, j)), (x.1 : ℝ)) =
                  ((m.count d * d : ℕ) : ℝ) := by
              intro d _
              rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
              simp [nsmul_eq_mul]
            rw [Finset.sum_congr rfl h1, ← Nat.cast_sum]
            have hsum_m : (∑ d ∈ m.toFinset, m.count d * d) = m.sum := by
              have haux : ∀ s : Multiset ℕ, (∑ d ∈ s.toFinset, s.count d * d) = s.sum := by
                intro s
                induction s using Multiset.induction with
                | empty => simp
                | cons a s ih =>
                  rw [Multiset.toFinset_cons, Multiset.sum_cons]
                  by_cases ha : a ∈ s.toFinset
                  · rw [Finset.insert_eq_of_mem ha]
                    have hsplit : (∑ d ∈ s.toFinset, Multiset.count d (a ::ₘ s) * d) =
                        (∑ d ∈ s.toFinset, s.count d * d) + a := by
                      rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add _ _ ha]
                      have hrest : ∑ d ∈ s.toFinset.erase a, Multiset.count d (a ::ₘ s) * d =
                          ∑ d ∈ s.toFinset.erase a, s.count d * d := by
                        refine Finset.sum_congr rfl fun d hd => ?_
                        rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hd).1]
                      rw [hrest, Multiset.count_cons_self]
                      ring
                    rw [hsplit, ih, add_comm]
                  · rw [Finset.sum_insert ha]
                    have hrest : ∑ d ∈ s.toFinset, Multiset.count d (a ::ₘ s) * d =
                        ∑ d ∈ s.toFinset, s.count d * d := by
                      refine Finset.sum_congr rfl fun d hd => ?_
                      have hne : d ≠ a := fun h => ha (h ▸ hd)
                      rw [Multiset.count_cons_of_ne hne]
                    have ha0 : s.count a = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)
                    rw [hrest, ih, Multiset.count_cons_self, ha0, zero_add, one_mul]
              exact haux m
            rw [hsum_m, hsum]
          rw [hnum, div_self hnpos.ne']
        exact htot
      have hscard : s.card + sᶜ.card = m.card := by
        rw [add_comm, Finset.card_compl_add_card, Fintype.card_coe, card_partLabels]
      have hmass_lt_half : DswCubicOT.Mark.mass (partWeight n m) s < 1 / 2 := by
        have hi' : (i : ℝ) + 1 ≤ 3420 := by exact_mod_cast hi
        have h1 : (((i : ℝ) + 1) / 7200) ≤ 19 / 40 := by linarith
        linarith [hmem.2]
      have hs_lt2 : s.card < 2 := by
        by_contra hge
        push_neg at hge
        have h2 : (2 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hge
        have : 2 * d ≤ DswCubicOT.Mark.mass (partWeight n m) s := by nlinarith
        linarith
      have hsc_lt2 : sᶜ.card < 2 := by
        by_contra hge
        push_neg at hge
        have h2 : (2 : ℝ) ≤ (sᶜ.card : ℝ) := by exact_mod_cast hge
        have : 2 * d ≤ DswCubicOT.Mark.mass (partWeight n m) sᶜ := by nlinarith
        linarith [hmem.1]
      have hs_pos : 0 < s.card := by
        by_contra h0
        have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
        subst he
        have hzero : DswCubicOT.Mark.mass (partWeight n m) ∅ = 0 := by
          simp [DswCubicOT.Mark.mass]
        rw [hzero] at hmem
        have hi_pos : (0 : ℝ) < (i : ℝ) / 7200 := by positivity
        linarith [hmem.1]
      have hsc_pos : 0 < sᶜ.card := by
        by_contra h0
        have he : sᶜ = ∅ := Finset.card_eq_zero.mp (by omega)
        have hzero : DswCubicOT.Mark.mass (partWeight n m) sᶜ = 0 := by
          rw [he]; simp [DswCubicOT.Mark.mass]
        linarith
      omega
    rw [hU0, mul_zero]

set_option maxHeartbeats 1200000 in
private lemma elem_cell_roughD_vanish {F : Type} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (i j : ℕ) (hj : 2400 ≤ j) (hji : j ≤ i) (hi : i < 3420)
    (hx4 : 7200 < 4 * (7200 - 2 * (j + 1)))
    (hix : 7200 < i + 2 * (7200 - 2 * (j + 1)))
    (f : ℝ → ℝ) (hf : ∀ t ∈ Set.Ico ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200), |f t| ≤ 1)
    (α β : ℝ) (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
    VanishesUniformly (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h
        (ZRawType n (Set.Ico ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200)) f)
        (ZRawType n (Set.Ico ((j : ℝ) / 7200) (((j : ℝ) + 1) / 7200)) (fun u => α * u + β))) := by
  have hq3 : 3 ≤ Fintype.card F := card_ge_three h2
  let bi := Set.Ico ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200)
  let bj := Set.Ico ((j : ℝ) / 7200) (((j : ℝ) + 1) / 7200)
  let g : ℝ → ℝ := fun u => α * u + β
  have hj_pos : (0 : ℝ) < (j : ℝ) / 7200 := by positivity
  have hj_lt : (j : ℝ) / 7200 < ((j : ℝ) + 1) / 7200 := by linarith
  have hj_half : ((j : ℝ) + 1) / 7200 < 1 / 2 := by
    have : (j : ℝ) + 1 ≤ 3420 := by exact_mod_cast (show j + 1 ≤ 3420 by omega)
    linarith
  have hi_half : ((i : ℝ) + 1) / 7200 < 1 / 2 := by
    have : (i : ℝ) + 1 ≤ 3420 := by exact_mod_cast (show i + 1 ≤ 3420 by omega)
    linarith
  have hg_bd : ∀ u ∈ bj, |g u| ≤ 2 := fun u hu => by
    have h1 : |α * u| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (hj_pos.le.trans hu.1)]
      have : u ≤ 1 := hu.2.le.trans (by linarith)
      nlinarith [abs_nonneg α]
    exact (abs_add_le (α * u) β).trans (by linarith)
  -- First prove `directedRoughDiscrepancy F κ n s h (ZRawType n bi f) (ZRawType n bj g)` vanishes.
  have hdir : VanishesUniformly (F := F) (fun κ n s h =>
      directedRoughDiscrepancy F κ n s h (ZRawType n bi f) (ZRawType n bj g)) := by
    let φ : ℝ → ℝ := fun t => if t ∈ bi then f t else 0
    have hφ : ∀ t, |φ t| ≤ 1 := fun t => by
      dsimp only [φ]; split_ifs with ht
      · exact hf t ht
      · norm_num
    -- 1. Unsigned mark `U n` vs `ZRawType n bj g` vanishes.
    have hU_van : VanishesUniformly (F := F) (fun κ n s h =>
        directedRoughDiscrepancy F κ n s h
          (unsignedMarkType n (19 / 40) φ) (ZRawType n bj g)) :=
      vanishesUniformly_unsignedMark_of_bounded hq3 (c := 19 / 40) (M_φ := 1) (C₁ := 0) (C₂ := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        φ hφ (fun n => ZRawType n bj g)
        (fun n _ m _ _ => by
          rw [zero_add]
          exact abs_ZRawType_le_two_pow (by norm_num : (0 : ℝ) ≤ 2) hg_bd m)
    -- 2. Model product `modelMeasure (U n) * modelMeasure (ZRawType n bj g)` vanishes.
    have hU_mod : VanishesUniformly (F := F) (fun κ n _ _ =>
        modelMeasure κ n (unsignedMarkType n (19 / 40) φ) *
          modelMeasure κ n (ZRawType n bj g)) :=
      unsigned_model_mul_Z_vanish hq3 (by norm_num) (by norm_num) (by norm_num) φ hφ hj_half g hg_bd
    -- 3. Model product `modelMeasure (ZRawType n bi f) * modelMeasure (ZRawType n bj g)` vanishes.
    have hZ_mod : VanishesUniformly (F := F) (fun κ n _ _ =>
        modelMeasure κ n (ZRawType n bi f) * modelMeasure κ n (ZRawType n bj g)) := by
      have hbi_hi : ∀ t ∈ bi, t ≤ 1 - (1 / 2 : ℝ) := fun t ht => by linarith [ht.2]
      have hbj_hi : ∀ t ∈ bj, t ≤ 1 - (1 / 2 : ℝ) := fun t ht => by linarith [ht.2]
      obtain ⟨CI, hCI, κI, hκI, hI⟩ := abs_modelMeasure_ZRawType_le (ζ := 1 / 2) (by norm_num) bi f
        hbi_hi hf 1
      obtain ⟨CJ, hCJ, κJ, hκJ, hJ⟩ := abs_modelMeasure_ZRawType_le (ζ := 1 / 2) (by norm_num) bj
        (fun u => (1 / 2 : ℝ) * g u) hbj_hi
        (fun u hu => by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith [hg_bd u hu]) 1
      intro ε hε
      refine ⟨min (min κI κJ) (min 1 (ε / (2 * CI * CJ))),
        lt_min (lt_min hκI hκJ) (lt_min zero_lt_one (by positivity)), fun κ hκ0 hκle => ?_⟩
      filter_upwards [hI κ hκ0 (hκle.trans ((min_le_left _ _).trans (min_le_left _ _))),
        hJ κ hκ0 (hκle.trans ((min_le_left _ _).trans (min_le_right _ _)))] with n hIn hJn
      intro _ _ _
      have hscale : ZRawType n bj g = fun m => 2 * ZRawType n bj (fun u => (1 / 2 : ℝ) * g u) m := by
        funext m; unfold ZRawType DswCubicOT.Char3ClosureAssembly.ZRaw; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_; split_ifs <;> ring
      rw [hscale, modelMeasure_const_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hκ1 : κ ≤ 1 := hκle.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hκε : κ ≤ ε / (2 * CI * CJ) := hκle.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [pow_one] at hIn hJn
      have hprod : |modelMeasure κ n (ZRawType n bi f)| *
          (2 * |modelMeasure κ n (ZRawType n bj (fun u => (1 / 2 : ℝ) * g u))|) ≤
          (CI * κ) * (2 * (CJ * κ)) :=
        mul_le_mul hIn (mul_le_mul_of_nonneg_left hJn (by norm_num)) (by positivity) (by positivity)
      have hκ2 : κ * κ ≤ κ := by nlinarith
      calc
        |modelMeasure κ n (ZRawType n bi f)| *
            (2 * |modelMeasure κ n (ZRawType n bj (fun u => (1 / 2 : ℝ) * g u))|)
          ≤ 2 * CI * CJ * (κ * κ) := by linarith
        _ ≤ 2 * CI * CJ * κ := mul_le_mul_of_nonneg_left hκ2 (by positivity)
        _ ≤ 2 * CI * CJ * (ε / (2 * CI * CJ)) := mul_le_mul_of_nonneg_left hκε (by positivity)
        _ = ε := by field_simp [hCI.ne', hCJ.ne']
    -- 4. Empirical difference `empiricalPairMeasure (W n) (ZRawType n bj g)` vanishes via min-prime deletion!
    let xN : ℕ := 7200 - 2 * (j + 1)
    have hxN_cast : (xN : ℝ) = 7200 - 2 * ((j : ℝ) + 1) := by
      have hle : 2 * (j + 1) ≤ 7200 := by omega
      dsimp only [xN]
      rw [Nat.cast_sub hle]; push_cast; ring
    let ε₀ : ℝ := min (((4 * (xN : ℝ) - 7200) / 57600)) (((i : ℝ) + 2 * (xN : ℝ) - 7200) / 57600)
    have hε₀_pos : 0 < ε₀ := by
      have h1 : (7200 : ℝ) < 4 * (xN : ℝ) := by exact_mod_cast hx4
      have h2 : (7200 : ℝ) < (i : ℝ) + 2 * (xN : ℝ) := by exact_mod_cast hix
      exact lt_min (by linarith) (by linarith)
    let d : ℝ := (xN : ℝ) / 7200 - ε₀
    have h4d_gt1 : 1 < 4 * d := by
      have h1 : ε₀ ≤ (4 * (xN : ℝ) - 7200) / 57600 := min_le_left _ _
      have h2 : (7200 : ℝ) < 4 * (xN : ℝ) := by exact_mod_cast hx4
      dsimp only [d]; linarith
    have ha2d_gt1 : 1 < (i : ℝ) / 7200 + 2 * d := by
      have h1 : ε₀ ≤ ((i : ℝ) + 2 * (xN : ℝ) - 7200) / 57600 := min_le_right _ _
      have h2 : (7200 : ℝ) < (i : ℝ) + 2 * (xN : ℝ) := by exact_mod_cast hix
      dsimp only [d]; linarith
    have hd0 : 0 < d := by linarith
    have hd2b : d + 2 * (((j : ℝ) + 1) / 7200) < 1 := by
      dsimp only [d]; rw [hxN_cast]; linarith
    have h4d_lt : 4 * d < 1 + (j : ℝ) / 7200 := by
      have hjR : (2400 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      dsimp only [d]; rw [hxN_cast]; linarith
    let W : ℕ → Multiset ℕ → ℝ := fun n m =>
      ZRawType n bi f m - unsignedMarkType n (19 / 40) φ m
    have hW_bd : ∀ n m, |W n m| ≤ 2 * (2 : ℝ) ^ m.card := fun n m => by
      have h1 : |ZRawType n bi f m| ≤ 1 * (2 : ℝ) ^ m.card :=
        abs_ZRawType_le_two_pow (n := n) zero_le_one hf m
      have h2 := abs_unsignedMarkType_le (n := n) (c := 19 / 40) zero_le_one hφ m
      dsimp only [W]
      have htri := abs_sub (ZRawType n bi f m) (unsignedMarkType n (19 / 40) φ m)
      linarith
    have hW_supp : ∀ (n : ℕ) (m : Multiset ℕ), 0 < n → m.sum = n → (∀ p ∈ m, d * (n : ℝ) ≤ (p : ℝ)) → W n m = 0 :=
      fun n m hn hsum hall => elem_peel_zero_of_all_ge hn (by omega) hi h4d_gt1 ha2d_gt1 f m hsum hall
    have hW_emp : VanishesUniformly (F := F) (fun κ n s h =>
        empiricalPairMeasure F κ n s h (W n) (ZRawType n bj g)) :=
      emp_min_prime_vanish h2 hj_pos hj_lt hj_half hd0 h4d_lt hd2b
        (by norm_num : (0 : ℝ) < 2) hα hβ W hW_bd hW_supp
    -- Combine: dir(Z_i, Z_j) = dir(U, Z_j) + emp(W, Z_j) + mod(U)*mod(Z_j) - mod(Z_i)*mod(Z_j)
    intro ε hε
    obtain ⟨k1, hk1, H1⟩ := hU_van (ε / 4) (by positivity)
    obtain ⟨k2, hk2, H2⟩ := hW_emp (ε / 4) (by positivity)
    obtain ⟨k3, hk3, H3⟩ := hU_mod (ε / 4) (by positivity)
    obtain ⟨k4, hk4, H4⟩ := hZ_mod (ε / 4) (by positivity)
    refine ⟨min (min k1 k2) (min k3 k4), lt_min (lt_min hk1 hk2) (lt_min hk3 hk4),
      fun κ hκ0 hκle => ?_⟩
    filter_upwards [
      H1 κ hκ0 (hκle.trans ((min_le_left _ _).trans (min_le_left _ _))),
      H2 κ hκ0 (hκle.trans ((min_le_left _ _).trans (min_le_right _ _))),
      H3 κ hκ0 (hκle.trans ((min_le_right _ _).trans (min_le_left _ _))),
      H4 κ hκ0 (hκle.trans ((min_le_right _ _).trans (min_le_right _ _)))] with n h1 h2' h3 h4
    intro s h hh
    have hid : directedRoughDiscrepancy F κ n s h (ZRawType n bi f) (ZRawType n bj g) =
        directedRoughDiscrepancy F κ n s h (unsignedMarkType n (19 / 40) φ) (ZRawType n bj g) +
        empiricalPairMeasure F κ n s h (W n) (ZRawType n bj g) +
        modelMeasure κ n (unsignedMarkType n (19 / 40) φ) * modelMeasure κ n (ZRawType n bj g) -
        modelMeasure κ n (ZRawType n bi f) * modelMeasure κ n (ZRawType n bj g) := by
      have hemp_add : empiricalPairMeasure F κ n s h (ZRawType n bi f) (ZRawType n bj g) =
          empiricalPairMeasure F κ n s h (unsignedMarkType n (19 / 40) φ) (ZRawType n bj g) +
          empiricalPairMeasure F κ n s h (W n) (ZRawType n bj g) := by
        rw [← empiricalPairMeasure_add_left]
        congr 1; funext m; dsimp only [W]; ring
      unfold directedRoughDiscrepancy
      rw [hemp_add]; ring
    rw [hid]
    have b1 := abs_le.mp (h1 s h hh)
    have b2 := abs_le.mp (h2' s h hh)
    have b3 := abs_le.mp (h3 s h hh)
    have b4 := abs_le.mp (h4 s h hh)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Symmetrize via `vanishesUniformly_roughDiscrepancy_of_directed`!
  exact vanishesUniformly_roughDiscrepancy_of_directed F
    (fun n => ZRawType n bi f) (fun n => ZRawType n bj g) hdir

private lemma vanish_finset_sum {F : Type} [Field F] [Fintype F] {ι : Type*}
    (S : Finset ι) (T : ι → ℝ → ℕ → Fˣ → Polynomial F → ℝ)
    (hT : ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F),
        (h ≠ 0 ∧ h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ Polynomial.degreeLT F n) →
        |T x κ n s h| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F),
        (h ≠ 0 ∧ h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ Polynomial.degreeLT F n) →
        |∑ x ∈ S, T x κ n s h| ≤ ε := by
  induction S using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨1, zero_lt_one, fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => ?_⟩
    simpa using hε.le
  | @insert a S ha ih =>
    intro ε hε
    obtain ⟨k1, hk1, H1⟩ := hT a (Finset.mem_insert_self a S) (ε / 2) (by positivity)
    obtain ⟨k2, hk2, H2⟩ := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx)) (ε / 2) (by positivity)
    refine ⟨min k1 k2, lt_min hk1 hk2, fun κ hκ0 hκle => ?_⟩
    filter_upwards [H1 κ hκ0 (hκle.trans (min_le_left _ _)),
      H2 κ hκ0 (hκle.trans (min_le_right _ _))] with n h1 h2
    intro s h hh
    rw [Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (by linarith [h1 s h hh, h2 s h hh])

private def elemC : ℝ := 428 / 1000
private def elemK : ℝ := 4769 / 216000000

private def elemStep (i : ℕ) : ℝ :=
  if 8 * (i + 1) ≥ 3 * 7200 then (0 : ℝ) else
  let t : ℝ := (i + 1 : ℝ) / 7200
  let m := max (1 / 3 + 2 / 7200) (min (9 / 20) (1 / 3 + (3) * (t - 1 / 3)))
  (⌊(10 : ℝ) ^ 9 * 7200 * (t - elemC) * (m - elemC) / (m - 1 / 3)⌋ : ℝ) / (10 ^ 9 * 7200)

private def elemKeep (i j : ℕ) : Prop :=
  let N : ℕ := 7200
  let x := N - 2 * (j + 1)
  ¬ (50 * j ≥ 17 * N ∧ 2 * i + 3 * j > 2 * N ∧ 4 * i + 3 * j > 3 * N ∧
      9 * i + 2 * j > 5 * N ∧ N + 2 * j > 3 * (i + 1)) ∧
  ¬ (4 * x > N ∧ i + 2 * x > N)

private def elemBox (i : ℕ) : Set ℝ := Set.Ico ((i : ℝ) / 7200) ((i + 1 : ℝ) / 7200)

private def elemCellTerm (F : Type) [Field F] [Fintype F]
    (x : ℕ × ℕ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) : ℝ :=
  let pair := fun (f g : ℝ → ℝ) =>
    roughDiscrepancy F κ n s h (ZRawType n (elemBox x.1) f) (ZRawType n (elemBox x.2) g)
  let t := fun u : ℝ => u - elemC
  let b := fun u : ℝ => u - 1 / 3
  let o := fun _ : ℝ => (1 : ℝ)
  (if x.1 = x.2 then (1 : ℝ) else 2) *
    (pair t t - elemStep x.1 * pair o b - elemStep x.2 * pair b o - elemK * pair o o)

private lemma four_margin_to_elemCellTerm (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (i j : ℕ) (hj : 2400 ≤ j) (hji : j ≤ i) (hi : i < 3420)
    (hfm : 50 * j ≥ 17 * 7200 ∧ 2 * i + 3 * j > 2 * 7200 ∧ 4 * i + 3 * j > 3 * 7200 ∧
      9 * i + 2 * j > 5 * 7200 ∧ 7200 + 2 * j > 3 * (i + 1)) :
    VanishesUniformly (F := F) (elemCellTerm F (i, j)) := by
  have hcell := Conjectures.TwinPrimes.OddtwinFourMarginCell F h2 i j hj hji hi hfm
    elemC elemK (elemStep i) (elemStep j)
  intro ε hε
  obtain ⟨k0, hk0, H0⟩ := hcell ε hε
  refine ⟨k0, hk0, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H0 κ hκ0 hκle] with n hn
  intro s h hh
  have heq : elemCellTerm F (i, j) κ n s h =
      let q : ℝ := Fintype.card F
      let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
        if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
        else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
      let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
      let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
      let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
      let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
        ∑ S : Finset ↥(labels m),
          let t := (∑ a ∈ S, wt n m a)
          if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
      let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
      let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
      let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
        (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
          let X := enc n x
          let Y := Polynomial.C (s:F)*X+h
          if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
              (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
          then f (typ X) * g (typ Y) else 0
      let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
        ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
          ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
            ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
      let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
        emp κ n s h f g - model κ n f * model κ n g
      let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
        (dir κ n s h f g + dir κ n s h g f)/2
      let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
      let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
      let t := fun x : ℝ => x - elemC
      let b := fun x : ℝ => x - 1 / 3
      let o := fun _ : ℝ => (1 : ℝ)
      (if i = j then (1 : ℝ) else 2) *
        (pair t t - elemStep i * pair o b - elemStep j * pair b o - elemK * pair o o) := by
    have hD : ∀ f g, roughDiscrepancy F κ n s h f g =
        let q : ℝ := Fintype.card F
        let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
          if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
          else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
        let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
        let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
        let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
        let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
          (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
            let X := enc n x
            let Y := Polynomial.C (s:F)*X+h
            if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
                (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
            then f (typ X) * g (typ Y) else 0
        let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
          ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
            ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
              ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
        let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
          emp κ n s h f g - model κ n f * model κ n g
        (dir κ n s h f g + dir κ n s h g f) / 2 := fun f g => by
      have hemp : ∀ u v, empiricalPairMeasure F κ n s h u v =
          (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * TubeSieve.sing h) *
            ∑ x : Fin n → F,
              let X := Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
              let Y := Polynomial.C (s:F)*X+h
              if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
                  (∀ j ∈ TubeSieve.shape X, roughCutoff κ n < j) ∧
                  (∀ j ∈ TubeSieve.shape Y, roughCutoff κ n < j)
              then u (TubeSieve.shape X) * v (TubeSieve.shape Y) else 0 := fun u v => by
        rw [empiricalPairMeasure_eq_mon κ n s h u v]
        congr 1
        exact (TubeSieve.mon_sum n _).symm
      dsimp only [roughDiscrepancy, directedRoughDiscrepancy]
      rw [hemp f g, hemp g f]
      have hs : TubeSieve.sing h =
          ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
            if π.val ∣ h then (1 - ((Fintype.card F : ℝ) ^ π.val.natDegree)⁻¹)⁻¹
            else 1 - (((Fintype.card F : ℝ) ^ π.val.natDegree) - 1)⁻¹ ^ 2 :=
        (TubeSieve.series_eq h).symm
      rw [hs]
      rfl
    have hZ : ∀ (u : ℕ), u < 3420 → ∀ (f : ℝ → ℝ),
        ZRawType n (elemBox u) f = fun m =>
          ∑ S : Finset ↥(partLabels m),
            let t := ∑ a ∈ S, partWeight n m a
            if t ∈ elemBox u then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0 := by
      intro u hu f
      funext m
      dsimp only [ZRawType, DswCubicOT.Char3ClosureAssembly.ZRaw,
        DswCubicOT.Mark.mass, DswCubicOT.Mark.mobiusSign]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hmem : (∑ a ∈ U, partWeight n m a) ∈ elemBox u
      · have hne : (∑ a ∈ U, partWeight n m a) ≠ 1 / 2 := by
          have hu' : (u : ℝ) + 1 ≤ 3420 := by exact_mod_cast hu
          have h2' : (∑ a ∈ U, partWeight n m a) < ((u : ℝ) + 1) / 7200 := hmem.2
          exact ne_of_lt (by linarith)
        simp only [hmem, hne, ↓reduceIte, one_mul]
      · simp only [hmem, ↓reduceIte]
    dsimp only [elemCellTerm]
    rw [hD, hD, hD, hD, hZ i hi, hZ i hi, hZ i hi, hZ j (hji.trans_lt hi),
      hZ j (hji.trans_lt hi), hZ j (hji.trans_lt hi)]
    rfl
  rw [heq]
  exact hn s h hh

private lemma elem_discarded_cell_vanish (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (i j : ℕ) (hj_lo : 2400 ≤ j) (hji : j ≤ i) (hi_hi : i < 3420) (hnot_keep : ¬ elemKeep i j) :
    VanishesUniformly (F := F) (elemCellTerm F (i, j)) := by
  dsimp only [elemKeep] at hnot_keep
  by_cases hfm : 50 * j ≥ 17 * 7200 ∧ 2 * i + 3 * j > 2 * 7200 ∧
      4 * i + 3 * j > 3 * 7200 ∧ 9 * i + 2 * j > 5 * 7200 ∧
      7200 + 2 * j > 3 * (i + 1)
  · exact four_margin_to_elemCellTerm F h2 i j hj_lo hji hi_hi hfm
  · have helim : 4 * (7200 - 2 * (j + 1)) > 7200 ∧ i + 2 * (7200 - 2 * (j + 1)) > 7200 := by
      by_contra hno
      exact hnot_keep ⟨hfm, hno⟩
    have ht_bd : ∀ u ∈ elemBox i, |u - elemC| ≤ 1 := fun u hu => by
      have h1 : (0 : ℝ) ≤ u := le_trans (by positivity) hu.1
      have h2' : u ≤ 1 := hu.2.le.trans (by
        have : (i : ℝ) + 1 ≤ 3420 := by exact_mod_cast hi_hi
        linarith)
      rw [abs_le]; constructor <;> linarith [show elemC = 428 / 1000 from rfl]
    have hb_bd : ∀ u ∈ elemBox i, |u - 1 / 3| ≤ 1 := fun u hu => by
      have h1 : (0 : ℝ) ≤ u := le_trans (by positivity) hu.1
      have h2' : u ≤ 1 := hu.2.le.trans (by
        have : (i : ℝ) + 1 ≤ 3420 := by exact_mod_cast hi_hi
        linarith)
      rw [abs_le]; constructor <;> linarith
    have ho_bd : ∀ u ∈ elemBox i, |(1 : ℝ)| ≤ 1 := fun _ _ => by norm_num
    have hv1 := elem_cell_roughD_vanish (F := F) h2 i j hj_lo hji hi_hi helim.1 helim.2
      (fun u => u - elemC) ht_bd 1 (-elemC) (by norm_num) (by norm_num [elemC])
    have hv2 := elem_cell_roughD_vanish (F := F) h2 i j hj_lo hji hi_hi helim.1 helim.2
      (fun _ => 1) ho_bd 1 (-(1 / 3)) (by norm_num) (by norm_num)
    have hv3 := elem_cell_roughD_vanish (F := F) h2 i j hj_lo hji hi_hi helim.1 helim.2
      (fun u => u - 1 / 3) hb_bd 0 1 (by norm_num) (by norm_num)
    have hv4 := elem_cell_roughD_vanish (F := F) h2 i j hj_lo hji hi_hi helim.1 helim.2
      (fun _ => 1) ho_bd 0 1 (by norm_num) (by norm_num)
    let M : ℝ := 2 * (1 + |elemStep i| + |elemStep j| + |elemK|) + 1
    have hM : 0 < M := by unfold M; positivity
    intro ε hε
    obtain ⟨k1, hk1, H1⟩ := hv1 (ε / M) (by positivity)
    obtain ⟨k2, hk2, H2⟩ := hv2 (ε / M) (by positivity)
    obtain ⟨k3, hk3, H3⟩ := hv3 (ε / M) (by positivity)
    obtain ⟨k4, hk4, H4⟩ := hv4 (ε / M) (by positivity)
    refine ⟨min (min k1 k2) (min k3 k4), lt_min (lt_min hk1 hk2) (lt_min hk3 hk4),
      fun κ hκ0 hκle => ?_⟩
    filter_upwards [
      H1 κ hκ0 (hκle.trans ((min_le_left _ _).trans (min_le_left _ _))),
      H2 κ hκ0 (hκle.trans ((min_le_left _ _).trans (min_le_right _ _))),
      H3 κ hκ0 (hκle.trans ((min_le_right _ _).trans (min_le_left _ _))),
      H4 κ hκ0 (hκle.trans ((min_le_right _ _).trans (min_le_right _ _)))] with n h1 h2' h3 h4
    intro s h hh
    have hf1 : (fun u : ℝ => (1 : ℝ) * u + -elemC) = (fun u => u - elemC) := by funext u; ring
    have hf2 : (fun u : ℝ => (1 : ℝ) * u + -(1 / 3 : ℝ)) = (fun u => u - 1 / 3) := by funext u; ring
    have hf4 : (fun u : ℝ => (0 : ℝ) * u + (1 : ℝ)) = (fun _ => (1 : ℝ)) := by funext _; ring
    have b1 : |roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun u => u - elemC))
        (ZRawType n (elemBox j) (fun u => u - elemC))| ≤ ε / M := by
      have := h1 s h hh; rwa [hf1] at this
    have b2 : |roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun _ => 1))
        (ZRawType n (elemBox j) (fun u => u - 1 / 3))| ≤ ε / M := by
      have := h2' s h hh; rwa [hf2] at this
    have b3 : |roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun u => u - 1 / 3))
        (ZRawType n (elemBox j) (fun _ => 1))| ≤ ε / M := by
      have := h3 s h hh; rwa [hf4] at this
    have b4 : |roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun _ => 1))
        (ZRawType n (elemBox j) (fun _ => 1))| ≤ ε / M := by
      have := h4 s h hh; rwa [hf4] at this
    dsimp only [elemCellTerm]
    have hfac : |(if i = j then (1 : ℝ) else 2)| ≤ 2 := by split_ifs <;> norm_num
    rw [abs_mul]
    have hcomb : |roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun u => u - elemC))
          (ZRawType n (elemBox j) (fun u => u - elemC)) -
        elemStep i * roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun _ => 1))
          (ZRawType n (elemBox j) (fun u => u - 1 / 3)) -
        elemStep j * roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun u => u - 1 / 3))
          (ZRawType n (elemBox j) (fun _ => 1)) -
        elemK * roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun _ => 1))
          (ZRawType n (elemBox j) (fun _ => 1))| ≤
        (1 + |elemStep i| + |elemStep j| + |elemK|) * (ε / M) := by
      have htri1 := abs_sub
        (roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun u => u - elemC))
          (ZRawType n (elemBox j) (fun u => u - elemC)) -
          elemStep i * roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun _ => 1))
            (ZRawType n (elemBox j) (fun u => u - 1 / 3)) -
          elemStep j * roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun u => u - 1 / 3))
            (ZRawType n (elemBox j) (fun _ => 1)))
        (elemK * roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun _ => 1))
          (ZRawType n (elemBox j) (fun _ => 1)))
      have htri2 := abs_sub
        (roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun u => u - elemC))
          (ZRawType n (elemBox j) (fun u => u - elemC)) -
          elemStep i * roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun _ => 1))
            (ZRawType n (elemBox j) (fun u => u - 1 / 3)))
        (elemStep j * roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun u => u - 1 / 3))
          (ZRawType n (elemBox j) (fun _ => 1)))
      have htri3 := abs_sub
        (roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun u => u - elemC))
          (ZRawType n (elemBox j) (fun u => u - elemC)))
        (elemStep i * roughDiscrepancy F κ n s h (ZRawType n (elemBox i) (fun _ => 1))
          (ZRawType n (elemBox j) (fun u => u - 1 / 3)))
      rw [abs_mul] at htri1 htri2 htri3
      have m2 := mul_le_mul_of_nonneg_left b2 (abs_nonneg (elemStep i))
      have m3 := mul_le_mul_of_nonneg_left b3 (abs_nonneg (elemStep j))
      have m4 := mul_le_mul_of_nonneg_left b4 (abs_nonneg elemK)
      linarith
    calc
      |(if i = j then (1 : ℝ) else 2)| * _
        ≤ 2 * ((1 + |elemStep i| + |elemStep j| + |elemK|) * (ε / M)) :=
            mul_le_mul hfac hcomb (abs_nonneg _) (by norm_num)
      _ = (2 * (1 + |elemStep i| + |elemStep j| + |elemK|)) * (ε / M) := by ring
      _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_right (by unfold M; linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε hM.ne'

theorem elem_discarded_sum_vanish (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (T : Finset (ℕ × ℕ))
    (hT : ∀ x ∈ T, 2400 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 < 3420 ∧ ¬ elemKeep x.1 x.2) :
    VanishesUniformly (F := F) (fun κ n s h =>
      ∑ x ∈ T, elemCellTerm F x κ n s h) :=
  vanish_finset_sum T (elemCellTerm F) (fun x hx => by
    obtain ⟨h1, h2', h3, h4⟩ := hT x hx
    exact elem_discarded_cell_vanish F h2 x.1 x.2 h1 h2' h3 h4)

set_option maxRecDepth 16000 in
theorem elem_discarded_main (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 428/1000
    let k : ℝ := 4769/216000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i+1:ℝ)/7200
      let m := max (1/3+2/7200) (min (9/20) (1/3+(3)*(t-1/3)))
      (⌊(10:ℝ)^9 * 7200 * (t-c)*(m-c)/(m-1/3)⌋ : ℝ) / (10^9 * 7200)
    let keep := fun i j : ℕ =>
      let N : ℕ := 7200
      let x := N-2*(j+1)
      ¬ (50*j ≥ 17*N ∧ 2*i+3*j>2*N ∧ 4*i+3*j>3*N ∧ 9*i+2*j>5*N ∧ N+2*j>3*(i+1)) ∧
      ¬ (4*x>N ∧ i+2*x>N)
    let live := grid.filter (fun p => keep p.1 p.2)
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let S := fun (T : Finset (ℕ × ℕ)) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      ∑ x ∈ T,
        let i := x.1
        let j := x.2
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - step i * pair o b - step j * pair b o - k * pair o o)
    vanish (fun κ n s h => S grid κ n s h - S live κ n s h) := by
  intro q sing enc good labels wt Z y typ emp vanish model dir D grid c k step keep live box S
  have hT_ok : ∀ x ∈ grid.filter (fun p => ¬ keep p.1 p.2),
      2400 ≤ x.2 ∧ x.2 ≤ x.1 ∧ x.1 < 3420 ∧ ¬ elemKeep x.1 x.2 := by
    intro x hx
    obtain ⟨hx_grid, hnot⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx_prod, hji⟩ := Finset.mem_filter.mp hx_grid
    obtain ⟨hi_mem, hj_mem⟩ := Finset.mem_product.mp hx_prod
    exact ⟨(Finset.mem_Ico.mp hj_mem).1, hji, (Finset.mem_Ico.mp hi_mem).2, hnot⟩
  intro ε hε
  obtain ⟨k0, hk0, H0⟩ := elem_discarded_sum_vanish F h2 (grid.filter (fun p => ¬ keep p.1 p.2)) hT_ok ε hε
  refine ⟨k0, hk0, fun κ hκ0 hκle => ?_⟩
  filter_upwards [H0 κ hκ0 hκle] with n hn
  intro s h hh
  have hterm_eq : ∀ x ∈ grid,
      (let i := x.1
       let j := x.2
       let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
       let t := fun x : ℝ => x-c
       let b := fun x : ℝ => x-1/3
       let o := fun _ : ℝ => (1:ℝ)
       (if i=j then (1:ℝ) else 2) *
         (pair t t - step i * pair o b - step j * pair b o - k * pair o o)) =
      elemCellTerm F x κ n s h := by
    intro x hx
    have hx_prod := (Finset.mem_filter.mp hx).1
    have hhi1 : x.1 < 3420 := (Finset.mem_Ico.mp (Finset.mem_product.mp hx_prod).1).2
    have hhi2 : x.2 < 3420 := (Finset.mem_Ico.mp (Finset.mem_product.mp hx_prod).2).2
    have hD_eq : ∀ u v, D κ n s h u v = roughDiscrepancy F κ n s h u v := fun u v => by
      have hemp : ∀ f g, emp κ n s h f g = empiricalPairMeasure F κ n s h f g := fun f g => by
        rw [empiricalPairMeasure_eq_mon κ n s h f g]
        have hsing : sing h = TubeSieve.sing h := TubeSieve.series_eq h
        dsimp only [emp]
        rw [hsing]
        have hq_eq : q = FqtShort.orderF F := rfl
        rw [hq_eq]
        congr 1
        exact TubeSieve.mon_sum (F := F) n (fun X =>
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, roughCutoff κ n < j) ∧
              (∀ j ∈ TubeSieve.shape Y, roughCutoff κ n < j)
          then f (TubeSieve.shape X) * g (TubeSieve.shape Y) else 0)
      dsimp only [D, dir, roughDiscrepancy, directedRoughDiscrepancy]
      rw [hemp u v, hemp v u]
      rfl
    have hZ_eq : ∀ (u : ℕ), u < 3420 → ∀ (f : ℝ → ℝ),
        Z n (box u) f = ZRawType n (elemBox u) f := fun u hu f => by
      funext m
      change (∑ U : Finset ↥(partLabels m),
        let t := ∑ a ∈ U, partWeight n m a
        if t ∈ elemBox u then (if t = 1 / 2 then (1 : ℝ) / 2 else 1) * f t * (-1 : ℝ) ^ Uᶜ.card else 0) =
        ∑ U : Finset ↥(partLabels m),
          if ∑ a ∈ U, partWeight n m a ∈ elemBox u then
            f (∑ a ∈ U, partWeight n m a) * (-1 : ℝ) ^ Uᶜ.card else 0
      refine Finset.sum_congr rfl fun U _ => ?_
      dsimp only
      by_cases hmem : (∑ a ∈ U, partWeight n m a) ∈ elemBox u
      · have hne : (∑ a ∈ U, partWeight n m a) ≠ 1 / 2 := by
          have hu' : (u : ℝ) + 1 ≤ 3420 := by exact_mod_cast hu
          have h2' : (∑ a ∈ U, partWeight n m a) < ((u : ℝ) + 1) / 7200 := hmem.2
          exact ne_of_lt (by linarith)
        rw [ite_eq_left hmem, ite_eq_left hmem, ite_eq_right hne, one_mul]
      · rw [ite_eq_right hmem, ite_eq_right hmem]
    dsimp only [elemCellTerm]
    simp_rw [hD_eq, hZ_eq x.1 hhi1, hZ_eq x.2 hhi2]
    rfl
  have hS_grid : S grid κ n s h = ∑ x ∈ grid, elemCellTerm F x κ n s h :=
    Finset.sum_congr rfl fun x hx => hterm_eq x hx
  have hS_live : S live κ n s h =
      ∑ x ∈ grid.filter (fun p => keep p.1 p.2), elemCellTerm F x κ n s h :=
    Finset.sum_congr rfl fun x hx => hterm_eq x (Finset.mem_filter.mp hx).1
  have hpart := Finset.sum_filter_add_sum_filter_not grid (fun p => keep p.1 p.2)
    (fun x => elemCellTerm F x κ n s h)
  have hdiff : S grid κ n s h - S live κ n s h =
      ∑ x ∈ grid.filter (fun p => ¬ keep p.1 p.2), elemCellTerm F x κ n s h := by
    rw [hS_grid, hS_live]
    linarith only [hpart]
  rw [hdiff]
  exact hn s h hh

end

end OddtwinElemDiscProof

theorem Conjectures.TwinPrimes.OddtwinElementaryDiscardedCells : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 428/1000
    let k : ℝ := 4769/216000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i+1:ℝ)/7200
      let m := max (1/3+2/7200) (min (9/20) (1/3+(3)*(t-1/3)))
      (⌊(10:ℝ)^9 * 7200 * (t-c)*(m-c)/(m-1/3)⌋ : ℝ) / (10^9 * 7200)
    let keep := fun i j : ℕ =>
      let N : ℕ := 7200
      let x := N-2*(j+1)
      ¬ (50*j ≥ 17*N ∧ 2*i+3*j>2*N ∧ 4*i+3*j>3*N ∧ 9*i+2*j>5*N ∧ N+2*j>3*(i+1)) ∧
      ¬ (4*x>N ∧ i+2*x>N)
    let live := grid.filter (fun p => keep p.1 p.2)
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let S := fun (T : Finset (ℕ × ℕ)) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      ∑ x ∈ T,
        let i := x.1
        let j := x.2
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - step i * pair o b - step j * pair b o - k * pair o o)
    vanish (fun κ n s h => S grid κ n s h - S live κ n s h)) := by
  classical
  intro F _ _ h2
  exact OddtwinElemDiscProof.elem_discarded_main F h2
