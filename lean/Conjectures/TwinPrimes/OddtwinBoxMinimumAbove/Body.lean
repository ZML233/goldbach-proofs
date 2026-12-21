import Conjectures.TwinPrimes.OddtwinBoxMinimumAbove.Decompose
import Conjectures.TwinPrimes.OddtwinBoxMinimumAbove.Target

namespace Above
open Polynomial Finset UniqueFactorizationMonoid FqtShort TubeSieve
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem body : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let both := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f : Multiset ℕ → Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    vanish (fun κ n s h => both κ n s h (test n))) := by
  classical
  intro F _ _ h2ne q sing enc good y typ both vanish ε hε
  have hp : 3 ≤ ringChar F := by
    have hp2 := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2ne
      have heq := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at heq
      simpa using heq
    omega
  letI : OddCarrier.Data (ringChar F) := DswLeastPrime.mkOddData3 F _ hp
  have ho : Odd (Fintype.card F) := TubeSieve.parity h2ne
  have hs1 : 0 < TubeSieve.sing (1 : Polynomial F) := TubeSieve.sing_pos ho one_ne_zero
  have hsing_eq : ∀ h : Polynomial F, sing h = TubeSieve.sing h := fun h =>
    TubeSieve.series_eq h
  let d : ℝ := 6199 / 20000
  have hYd : (3099 : ℝ) / 10000 < d := by norm_num [d]
  let εb : ℝ := ε * TubeSieve.sing (1 : Polynomial F) / 16
  have he : 0 < εb := by unfold εb; positivity
  obtain ⟨k, hk, hb⟩ := AboveFar.target_bound d (240/1000) (309/1000) εb
    (by norm_num [d]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [d]) he
  refine ⟨min (k/2) (1/10), by positivity, fun κ hκ0 hκ => ?_⟩
  have hκ10 := hκ.trans (min_le_right _ _)
  obtain ⟨N, hN⟩ := hb κ hκ0 (lt_of_le_of_lt (hκ.trans (min_le_left _ _)) (by linarith only [hk]))
  filter_upwards [Filter.eventually_ge_atTop (max N 100)] with n hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn100 : 100 ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hy_cut : y κ n = ⌊κ * (n : ℝ)⌋₊ := by
    have h1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
    have h2 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) - 1 := by nlinarith only [h1, hκ10, hn100']
    have h3 : ⌊κ * (n : ℝ)⌋₊ ≤ n - 1 := by
      have : ⌊κ * (n : ℝ)⌋₊ + 1 ≤ n := by exact_mod_cast (show (⌊κ * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (n : ℝ) by linarith only [h2])
      omega
    exact min_eq_left h3
  set y0 : ℕ := ⌊κ * (n : ℝ)⌋₊
  intro s h hgood
  obtain ⟨hh0, hh_degLT⟩ := hgood
  have hsh : 0 < TubeSieve.sing h := TubeSieve.sing_pos ho hh0
  have hq_pos : 0 < FqtShort.orderF F := FqtShort.order_pos
  have hpre_nn : 0 ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) := by positivity
  have hsum_mon :
      both κ n s h (test n) =
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        ∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
          then test n (TubeSieve.shape X) (TubeSieve.shape Y)
          else 0 := by
    dsimp only [both]
    rw [hsing_eq h]
    congr 1
    refine (TubeSieve.mon_sum n (fun X =>
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
      then test n (typ X) (typ Y)
      else 0)).trans ?_
    refine Finset.sum_congr rfl fun X _ => ?_
    dsimp only [typ, TubeSieve.shape]
    rw [hy_cut]
    exact if_congr Iff.rfl rfl rfl
  rw [hsum_mon]
  have hh_vec : h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ OddGoldbach.vectors n :=
    OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh_degLT)
  have hm : marks n ⊆ DswLeastPrime.degRange (240/1000) (309/1000) n := by
    intro t ht
    obtain ⟨htn, hl, hu⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨htn, (le_div_iff₀ hn_pos).mp hl, (div_le_iff₀ hn_pos).mp hu.le⟩
  have hbound := hN n hnN (s : F) s.ne_zero h hh0 hh_vec (marks n) hm (f n)
    (fun _ ht => bounded ht) (fun _ ht => support ht)
  let total := ∑ t ∈ marks n, DswLeastPrime.targetRealSum d ((t:ℝ)/n) ((t:ℝ)/n)
    y0 n (s : F) h (f n t)
  have hrewrite :
      (∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
          then test n (TubeSieve.shape X) (TubeSieve.shape Y)
          else 0) = 16 * total := by
    unfold total DswLeastPrime.targetRealSum
    rw [← EightSecondProof.monics_eq_mon hp n, Finset.sum_comm (s := marks n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun X hX => ?_
    obtain ⟨hXm,hXd⟩ := OddGoldbach.mem_monics.mp hX
    have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
    have hrough := EightSecondProof.dswRough_iff_rough_shape hp (y := y0) (n := n) hXm hGmon.1
    let Y := DswLeastPrime.dswG (s:F) h X
    have hsum : (TubeSieve.shape X).sum = n := (TubeSieve.shape_sum hXm).trans hXd
    by_cases hr : DswCartierPellet.dswRough y0 (X * Y)
    · trans test n (TubeSieve.shape X) (TubeSieve.shape Y)
      · apply @ite_eq_left
        exact ⟨hGmon.1, hGmon.2, hrough.mp hr⟩
      have hYsq : Squarefree Y := (squarefree_mul_iff.mp hr.1).2.2
      rw [decompose hp hn100 _ hsum hGmon.1 hGmon.2 hYsq]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      by_cases hex : ∃ j ∈ DswLeastPrime.degType X, (j:ℝ) < d * (n:ℝ)
      · symm
        apply @ite_eq_left
        exact ⟨hr,hex⟩
      · have hzero : f n t (TubeSieve.shape X) = 0 := by
          apply @ite_eq_left
          intro j hj
          exact (mul_lt_mul_of_pos_right hYd hn_pos).trans_le
            (le_of_not_gt (fun hlt => hex ⟨j,hj,hlt⟩))
        rw [hzero, zero_mul]
        symm
        apply @ite_eq_right
        exact fun hcond => hex hcond.2
    · trans 0
      · apply @ite_eq_right
        exact fun hc => hr (hrough.mpr hc.2.2)
      symm
      apply mul_eq_zero_of_right
      refine Finset.sum_eq_zero fun t ht => ?_
      apply @ite_eq_right
      exact fun hc => hr hc.1
  rw [hrewrite, abs_mul, abs_of_nonneg hpre_nn, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
  have hav := EightSecondProof.avoid_le_sing_ratio hp ho hh0 y0
  have hq_eq : (OddCarrier.𝓺 : ℝ) = FqtShort.orderF F := rfl
  rw [hq_eq] at hbound
  calc
    _ ≤ (n:ℝ)^2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
          (16 * (εb * FqtShort.orderF F ^ n * (((y0:ℝ)+1)^2 / (n:ℝ)^2) * OddGoldbach.avoid y0 h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound (by norm_num)) hpre_nn
    _ = (16 * εb) * (((y0:ℝ)+1)^2 * OddGoldbach.avoid y0 h) / TubeSieve.sing h := by
      have hqne : FqtShort.orderF F ^ n ≠ 0 := pow_ne_zero _ hq_pos.ne'
      field_simp
    _ ≤ (16 * εb) * (TubeSieve.sing h / TubeSieve.sing (1 : Polynomial F)) / TubeSieve.sing h := by
      gcongr
    _ = ε := by unfold εb; field_simp

end Above
