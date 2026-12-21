import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Bridge
import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Subband
import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Tail

namespace EightSecondProof

open Polynomial Finset UniqueFactorizationMonoid FqtShort TubeSieve
open scoped Classical

private lemma abel_sum_Icc (g : ℕ → ℝ) (n u₀ u₁ : ℕ) (hle : u₀ ≤ u₁) :
    (∑ u' ∈ Icc u₀ u₁, ((u' : ℝ) / (n : ℝ) - 425/1000) * g u') =
      ((u₁ : ℝ) / (n : ℝ) - 425/1000) * (∑ u' ∈ Icc u₀ u₁, g u') -
      (1 / (n : ℝ)) * ∑ m ∈ Ico u₀ u₁, (∑ u' ∈ Icc u₀ m, g u') := by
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

private lemma box_bound (n : ℕ) (m : Multiset ℕ) {l r : ℝ} (hl : 0 < l) (hr : r < 1/2) :
    |∑ S : Finset ↥(mLabels m),
      let t := ∑ a ∈ S, mWt n m a
      if t ∈ Set.Ico l r then
        (if t = 1/2 then (1:ℝ)/2 else 1) * (t-425/1000) * (-1:ℝ)^Sᶜ.card else 0| ≤
      (2:ℝ)^m.card := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ S : Finset ↥(mLabels m),
      |(let t := ∑ a ∈ S, mWt n m a
        if t ∈ Set.Ico l r then
          (if t = 1/2 then (1:ℝ)/2 else 1) * (t-425/1000) * (-1:ℝ)^Sᶜ.card else 0)| ≤ 1 := by
    intro S
    dsimp only
    split
    next ht =>
      have hne : (∑ a ∈ S, mWt n m a) ≠ 1/2 := ne_of_lt (ht.2.trans hr)
      rw [ite_eq_right hne, one_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    next => norm_num
  refine (sum_le_sum fun S _ => hpt S).trans ?_
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels, nsmul_eq_mul, mul_one]
  norm_cast

set_option maxHeartbeats 3000000 in
theorem body : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ a b l e dY : ℝ, 0 < a → a < b → b < 1/2 → 0 < l → l < e → e < 1/2 →
    0 < dY → 4*dY < 1+a → dY+2*b < 1 →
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
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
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
    let minGe := fun (n : ℕ) (d : ℝ) (f : Multiset ℕ → ℝ) (m : Multiset ℕ) =>
      if ∀ x ∈ m, d * (n:ℝ) < (x:ℝ) then f m else 0
    vanish (fun κ n s h => emp κ n s h
      (fun m => Zc n (425/1000) (Set.Ico l e) m - minGe n dY (Zc n (425/1000) (Set.Ico l e)) m)
      (Zc n (425/1000) (Set.Ico a b)))) := by
  classical
  intro F _ _ h2ne a b l e dY ha hab hb hl hle he hdY h4d hd2
  intro q sing enc good labels wt Z Zc y typ emp vanish minGe ε hε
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
  have hbpos : 0 < b := ha.trans hab
  obtain ⟨d, hYd, hd⟩ := exists_between
    (show dY < min ((1+a)/4) (1-2*b) from lt_min (by linarith) (by linarith))
  have hd0 := hdY.trans hYd
  have hd4 : 4*d < 1+a := by linarith [(lt_min_iff.mp hd).1]
  have hdU : d + 2*b < 1 := by linarith [(lt_min_iff.mp hd).2]
  let peeled := fun (n : ℕ) (m : Multiset ℕ) =>
    Zc n (425/1000) (Set.Ico l e) m - minGe n dY (Zc n (425/1000) (Set.Ico l e)) m
  change ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ᶠ n in Filter.atTop, ∀ s h, good n s h →
      |emp κ n s h (peeled n) (Zc n (425/1000) (Set.Ico a b))| ≤ ε
  have ho : Odd (Fintype.card F) := TubeSieve.parity h2ne
  have hs1 : 0 < TubeSieve.sing (1 : Polynomial F) := TubeSieve.sing_pos ho one_ne_zero
  have hsing_eq : ∀ h : Polynomial F, sing h = TubeSieve.sing h := fun h =>
    TubeSieve.series_eq h
  have hZeq (n : ℕ) (l r : ℝ) (m : Multiset ℕ) :
      Zc n (425/1000) (Set.Ico l r) m =
        ∑ S : Finset ↥(mLabels m),
          let t := ∑ a ∈ S, mWt n m a
          if t ∈ Set.Ico l r then
            (if t = 1/2 then (1:ℝ)/2 else 1) * (t-425/1000) * (-1:ℝ)^Sᶜ.card else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [wt, mWt]
    by_cases ht : (∑ a ∈ S, (a.1.1 : ℝ) / (n : ℝ)) ∈ Set.Ico l r
    · simp only [ht, ↓reduceIte]
      symm
      apply @ite_eq_left
      exact ht
    · simp only [ht, ↓reduceIte]
      symm
      apply @ite_eq_right
      exact ht
  have hZ_bound (n : ℕ) (m : Multiset ℕ) {l r : ℝ} (hl : 0 < l) (hr : r < 1/2) :
      |Zc n (425/1000) (Set.Ico l r) m| ≤ (2 : ℝ)^m.card := by
    rw [hZeq]
    exact box_bound n m hl hr
  have hpeel_bound : ∀ n m, |peeled n m| ≤ 6 * (2 : ℝ)^m.card := fun n m => by
    dsimp only [peeled, minGe]
    split
    · rw [sub_self, abs_zero]; positivity
    · rw [sub_zero]
      exact (hZ_bound n m hl he).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨k_tail, hk_tail, htail_main⟩ :=
    OddtwinEightTail.high_omega_tail_vanish (F := F) ho (by norm_num : (0 : ℝ) ≤ 6)
      (f := peeled) (g := fun n => Zc n (425/1000) (Set.Ico a b))
      hpeel_bound (fun n m => hZ_bound n m ha hb) (by positivity : 0 < ε / 2)
  let ε_b : ℝ := (ε / 2) * TubeSieve.sing (1 : Polynomial F) / 6
  have hε_b : 0 < ε_b := by unfold ε_b; positivity
  obtain ⟨k_body, hk_body, hbody_main⟩ :=
    EightSecondSubband.target_real_subband_bound_96 d a b ε_b hd0 ha hab hb hd4 hdU hε_b
  let k : ℝ := min (min k_tail (k_body / 2)) (1 / 10)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_tail : κ ≤ k_tail := hκk.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_body : κ < k_body := by
    have h1 : κ ≤ k_body / 2 := hκk.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hκ10 : κ ≤ 1 / 10 := hκk.trans (min_le_right _ _)
  obtain ⟨N_body, hN_body⟩ := hbody_main κ hκ0 hκ_body
  obtain ⟨N_ab, hN_ab⟩ := exists_nat_gt (2 / (b-a))
  filter_upwards [htail_main κ hκ0 hκ_tail, Filter.eventually_ge_atTop (max N_body 100),
    Filter.eventually_ge_atTop N_ab] with n htail_n hn hn_ab
  have hn_body : N_body ≤ n := (le_max_left _ _).trans hn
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
      emp κ n s h (peeled n) (Zc n (425/1000) (Set.Ico a b)) =
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        ∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
          then peeled n (TubeSieve.shape X) * Zc n (425/1000) (Set.Ico a b) (TubeSieve.shape Y)
          else 0 := by
    dsimp only [emp]
    rw [hsing_eq h]
    congr 1
    refine (TubeSieve.mon_sum n (fun X =>
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
      then peeled n (typ X) * Zc n (425/1000) (Set.Ico a b) (typ Y)
      else 0)).trans ?_
    refine Finset.sum_congr rfl fun X _ => ?_
    dsimp only [typ, TubeSieve.shape]
    rw [hy_cut]
    exact if_congr Iff.rfl rfl rfl
  rw [hsum_mon]
  let M_cut : ℝ := 6 * (κ⁻¹ ^ 12) ^ 8
  have hM_pos : 0 < M_cut := by unfold M_cut; positivity
  let f_norm : Multiset ℕ → ℝ := fun m =>
    if (2 : ℝ) ^ m.card ≤ (κ⁻¹ ^ 12) ^ 8 then peeled n m / M_cut else 0
  have hf_norm : ∀ m, |f_norm m| ≤ 1 := fun m => by
    dsimp only [f_norm]
    split_ifs with hle
    · rw [abs_div, abs_of_pos hM_pos]
      refine div_le_one_of_le₀ ?_ hM_pos.le
      exact (hpeel_bound n m).trans (by
        unfold M_cut
        exact mul_le_mul_of_nonneg_left hle (by norm_num))
    · norm_num
  -- 按因子个数分开估计两个和。
  let bodySum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
      then (M_cut * f_norm (TubeSieve.shape X)) *
            Zc n (425/1000) (Set.Ico a b) (TubeSieve.shape Y)
      else 0
  let tailSum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j) ∧
          (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card
      then peeled n (TubeSieve.shape X) *
            Zc n (425/1000) (Set.Ico a b) (TubeSieve.shape Y)
      else 0
  have hdecomp :
      (∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
        then peeled n (TubeSieve.shape X) * Zc n (425/1000) (Set.Ico a b) (TubeSieve.shape Y)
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
    have h1 : |tailSum| ≤ ∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, TubeSieve.cutoff κ n < j) ∧
            (∀ j ∈ TubeSieve.shape Y, TubeSieve.cutoff κ n < j) ∧
            (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card
        then |peeled n (TubeSieve.shape X) * Zc n (425/1000) (Set.Ico a b) (TubeSieve.shape Y)|
        else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
      dsimp only
      have hcut_eq : TubeSieve.cutoff κ n = y0 := hy_cut
      rw [hcut_eq]
      split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left h1 hpre_nn).trans (htail_n s h hh0)
  set u₀ : ℕ := ⌈a * (n : ℝ)⌉₊
  set u₁ : ℕ := ⌈b * (n : ℝ)⌉₊ - 1
  have hu0_le_u1 : u₀ ≤ u₁ := by
    have h1 : 2 / (b-a) < (n : ℝ) := hN_ab.trans_le (Nat.cast_le.mpr hn_ab)
    have h2 := (div_lt_iff₀ (sub_pos.mpr hab)).mp h1
    have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ a * (n : ℝ))
    have h4 := Nat.le_ceil (b * (n : ℝ))
    have h5 : (u₀ : ℝ) < (⌈b * (n : ℝ)⌉₊ : ℝ) := by
      dsimp only [u₀]
      linarith only [h2, h3, h4]
    have h6 : u₀ < ⌈b * (n : ℝ)⌉₊ := by exact_mod_cast h5
    omega
  have hu0_ge : a ≤ (u₀ : ℝ) / (n : ℝ) :=
    (le_div_iff₀ hn_pos).mpr (Nat.le_ceil _)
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
  have hbody_eq_abel : bodySum = M_cut * ∑ u' ∈ Finset.Icc u₀ u₁, ((u' : ℝ) / (n : ℝ) - 425/1000) * slice u' := by
    have h1 : bodySum = M_cut * ∑ X ∈ OddGoldbach.monics n,
        let Y := DswLeastPrime.dswG (s : F) h X
        if DswCartierPellet.dswRough y0 (X * Y) ∧
            (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
        then f_norm (DswLeastPrime.degType X) *
              Zc n (425/1000) (Set.Ico a b) (DswLeastPrime.degType Y)
        else 0 := by
      dsimp only [bodySum]
      rw [← EightSecondProof.monics_eq_mon hp n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun X hX => ?_
      have hXm : X.Monic := (OddGoldbach.mem_monics.mp hX).1
      have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
      have hrough_iff := EightSecondProof.dswRough_iff_rough_shape hp (y := y0) (n := n) hXm hGmon.1
      dsimp only [DswLeastPrime.dswG, DswLeastPrime.degType, TubeSieve.shape] at hGmon hrough_iff ⊢
      by_cases hr : DswCartierPellet.dswRough y0 (X * (Polynomial.C (s : F) * X + h))
      · trans M_cut * f_norm ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) *
          Zc n (425/1000) (Set.Ico a b)
            ((UniqueFactorizationMonoid.normalizedFactors (Polynomial.C (s : F) * X + h)).map Polynomial.natDegree)
        · apply @ite_eq_left
          exact ⟨hGmon.1, hGmon.2, hrough_iff.mp hr⟩
        by_cases hex : ∃ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
            (j : ℝ) < d * (n : ℝ)
        · simp only [hr, hex, and_self, ↓reduceIte]
          exact mul_assoc _ _ _
        · simp only [hex, and_false, ↓reduceIte, mul_zero]
          have hno : ∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
              dY * (n : ℝ) < (j : ℝ) := by
            intro j hj
            exact (mul_lt_mul_of_pos_right hYd hn_pos).trans_le
              (le_of_not_gt (fun hlt => hex ⟨j, hj, hlt⟩))
          have hf0 : f_norm ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) = 0 := by
            dsimp only [f_norm, peeled, minGe]
            split
            · rw [sub_self, zero_div]
            · rfl
          simp only [hf0, mul_zero, zero_mul]
      · have hncond : ¬ (DswCartierPellet.dswRough y0 (X * (Polynomial.C (s : F) * X + h)) ∧
            ∃ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
            (j : ℝ) < d * (n : ℝ)) := fun hc => hr hc.1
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
               Zc n (425/1000) (Set.Ico a b) (DswLeastPrime.degType Y)
         else 0) =
        ∑ u' ∈ Finset.Icc u₀ u₁, ((u' : ℝ) / (n : ℝ) - 425/1000) *
          (let Y := DswLeastPrime.dswG (s : F) h X
           if DswCartierPellet.dswRough y0 (X * Y) ∧
               (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
           then f_norm (DswLeastPrime.degType X) *
                 ∑ D ∈ (DswCartierPellet.dswUpto n).filter (fun D => D ∣ Y ∧ D.natDegree = u'),
                   (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (Y / D)).card
           else 0) := by
      intro X hX
      dsimp only
      by_cases hcond : DswCartierPellet.dswRough y0 (X * DswLeastPrime.dswG (s : F) h X) ∧
          (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
      · rw [ite_eq_left hcond]
        have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
        have hYsq : Squarefree (DswLeastPrime.dswG (s : F) h X) :=
          (squarefree_mul_iff.mp hcond.1.1).2.2
        have hZ_sl := EightSecondProof.sqfree_Z_eq_sum_slices hp ha hb hbpos hn1 rfl rfl hGmon.1 hGmon.2 hYsq
        rw [hZeq, hZ_sl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [ite_eq_left hcond]
        ring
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
    have ha := (OddGoldbach.avoid_positive y0 h).le
    unfold B_val
    positivity
  have hbody_abs : |bodySum| ≤ M_cut * B_val := by
    rw [hbody_eq_abel, EightSecondProof.abel_sum_Icc slice n u₀ u₁ hu0_le_u1,
      abs_mul, abs_of_pos hM_pos]
    refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
    have htri := abs_sub (((u₁ : ℝ) / (n : ℝ) - 425/1000) * ∑ u' ∈ Finset.Icc u₀ u₁, slice u')
      ((1 / (n : ℝ)) * ∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u')
    have h1 : |((u₁ : ℝ) / (n : ℝ) - 425/1000) * ∑ u' ∈ Finset.Icc u₀ u₁, slice u'| ≤
        (1/2) * B_val := by
      rw [abs_mul]
      have hbound : |(u₁ : ℝ) / (n : ℝ) - 425/1000| ≤ 1/2 := by
        have hnon : 0 ≤ (u₁ : ℝ) / (n : ℝ) := by positivity
        rw [abs_le]
        constructor <;> linarith only [hnon, hu1_le, hb]
      exact mul_le_mul hbound (hprefix_bound u₁ (Finset.mem_Icc.mpr ⟨hu0_le_u1, le_rfl⟩))
        (abs_nonneg _) (by norm_num)
    have h2 : |(1 / (n : ℝ)) * ∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
        ((u₁ - u₀ : ℕ) : ℝ) / (n : ℝ) * B_val := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hs : |∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'| ≤
          ((u₁ - u₀ : ℕ) : ℝ) * B_val := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun m hm => hprefix_bound m (Finset.Ico_subset_Icc_self hm)).trans ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      calc
        1 / (n : ℝ) * |∑ m ∈ Finset.Ico u₀ u₁, ∑ u' ∈ Finset.Icc u₀ m, slice u'|
            ≤ 1 / (n : ℝ) * (((u₁ - u₀ : ℕ) : ℝ) * B_val) :=
              mul_le_mul_of_nonneg_left hs (by positivity)
        _ = ((u₁ - u₀ : ℕ) : ℝ) / (n : ℝ) * B_val := by ring
    have hle' : ((u₁ - u₀ : ℕ) : ℝ) ≤ (u₁ : ℝ) := by exact_mod_cast Nat.sub_le u₁ u₀
    have hdiv : ((u₁ - u₀ : ℕ) : ℝ) / (n : ℝ) ≤ 1/2 :=
      (div_le_div_of_nonneg_right hle' hn_pos.le).trans (hu1_le.trans hb.le)
    have h2' := h2.trans (mul_le_mul_of_nonneg_right hdiv hB_nn)
    linarith only [htri, h1, h2']
  have hbody_le :
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum| ≤ ε / 2 := by
    have hav := EightSecondProof.avoid_le_sing_ratio hp ho hh0 y0
    have hq_eq : (OddCarrier.𝓺 : ℝ) = FqtShort.orderF F := rfl
    have hMB : M_cut * B_val =
        (6 * ε_b) * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by
      unfold M_cut B_val
      rw [hq_eq]
      have hkinv : (κ⁻¹ ^ 12) ^ 8 * (κ ^ 12) ^ 8 = 1 := by
        rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ hκ0.ne', one_pow, one_pow]
      calc
        6 * (κ⁻¹ ^ 12) ^ 8 * (ε_b * (κ ^ 12) ^ 8 * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h)
            = (6 * ε_b) * ((κ⁻¹ ^ 12) ^ 8 * (κ ^ 12) ^ 8) * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by ring
        _ = (6 * ε_b) * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by rw [hkinv, mul_one]
    calc
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum|
          ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * (M_cut * B_val) :=
            mul_le_mul_of_nonneg_left hbody_abs hpre_nn
      _ = (6 * ε_b) * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / TubeSieve.sing h := by
            rw [hMB]
            have hqne : FqtShort.orderF F ^ n ≠ 0 := pow_ne_zero _ hq_pos.ne'
            field_simp
      _ ≤ (6 * ε_b) * (TubeSieve.sing h / TubeSieve.sing (1 : Polynomial F)) / TubeSieve.sing h := by
            gcongr
      _ = ε / 2 := by
            unfold ε_b
            field_simp
  rw [hdecomp, abs_mul, abs_of_nonneg hpre_nn]
  have htri := abs_add_le bodySum tailSum
  have hmul := mul_le_mul_of_nonneg_left htri hpre_nn
  rw [mul_add] at hmul
  linarith

end EightSecondProof
