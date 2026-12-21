import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.Group
import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.Bridge
import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.BaseTarget

namespace BoxSingle

open Polynomial Finset UniqueFactorizationMonoid FqtShort TubeSieve
open BoxBase (peeled peeled_bound)
open scoped Classical

private lemma piece_bound (l e dY R : ℝ) (lam : ℕ → ℝ) (n : ℕ)
    (hl : 0 < l) (he : e < 1/2) (hb : ∀ j, 0 ≤ lam j ∧ lam j ≤ 1)
    (hRd : R/2 < dY) (m : Multiset ℕ) :
    |piece l e dY R lam n m| ≤ (2:ℝ)^m.card := by
  rw [piece_eq l e dY R lam n m hRd]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans ?_
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact mark_bound l e dY R lam n hl he hb _ S
  · rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe,
      EightSecondProof.card_mLabels, nsmul_eq_mul, mul_one]
    norm_cast

private lemma piece_eq_Z_real {F : Type} [Field F] [Fintype F] {p : ℕ} [CharP F p]
    (hp : 3 ≤ p) {n : ℕ} (hn : 1 ≤ n) (l e dY R : ℝ) (lam : ℕ → ℝ) (hRd : R/2 < dY)
    {G : Polynomial F} (hG : G.Monic) (hg : G.natDegree = n) (hsq : Squarefree G) :
    letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
    piece l e dY R lam n (DswLeastPrime.degType G) =
      BoxBase.Z_real (fun D => mark l e dY R lam n Polynomial.natDegree (FqtShort.pr D))
        l (e+R) n G := by
  letI : OddCarrier.Data p := DswLeastPrime.mkOddData3 F p hp
  rw [piece_eq l e dY R lam n _ hRd]
  exact sum_eq_Z_real hp hn l (e+R) (@mark l e dY R lam n)
    (@mark_map l e dY R lam n) (@mark_supp l e dY R lam n) hG hg hsq

set_option maxHeartbeats 3000000 in
theorem body : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ a b l e dY R dX w : ℝ, 0 < a → b < 1/2 → 0 < l → l < e → e < 1/2 →
    0 < dX → dX < l → dX + 2*(e+R) < 1 → 0 < R → R/2 < dY → 0 ≤ w → w ≤ 1 →
    ∀ lam : ℝ → ℕ → ℕ → ℝ, (∀ κ n j, 0 ≤ lam κ n j ∧ lam κ n j ≤ 1) →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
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
    vanish (fun κ n s h => emp κ n s h (peeled a b w dX n) (piece l e dY R (lam κ n) n))) := by
  classical
  intro F _ _ h2ne a b l e dY R dX w ha hb hl hle he hdX hxl hxe hR hRd hw0 hw1 lam hlam
  intro q sing enc good y typ emp vanish ε hε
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
  obtain ⟨d, hXd, hd⟩ := exists_between
    (show dX < min l (1-2*(e+R)) from lt_min hxl (by linarith only [hxe]))
  have hd0 := hdX.trans hXd
  have hdl := (lt_min_iff.mp hd).1
  have hleR : l < e+R := by linarith only [hle, hR]
  have heR : e+R < 1/2 := by linarith only [hdX, hxe]
  have hdU : d + 2*(e+R) < 1 := by linarith only [(lt_min_iff.mp hd).2]
  have ho : Odd (Fintype.card F) := TubeSieve.parity h2ne
  have hs1 : 0 < TubeSieve.sing (1 : Polynomial F) := TubeSieve.sing_pos ho one_ne_zero
  have hsing_eq : ∀ h : Polynomial F, sing h = TubeSieve.sing h := fun h =>
    TubeSieve.series_eq h
  have hpeel_bound := peeled_bound a b w dX ha hb hw0 hw1
  obtain ⟨k_tail, hk_tail, htail_main⟩ :=
    OddtwinEightTail.high_omega_tail_vanish (F := F) ho (by norm_num : (0 : ℝ) ≤ 6)
      (f := peeled a b w dX) (g := fun _ m => (2:ℝ)^m.card)
      hpeel_bound (fun _ _ => le_of_eq (abs_of_nonneg (by positivity))) (by positivity : 0 < ε / 2)
  let ε_b : ℝ := (ε / 2) * TubeSieve.sing (1 : Polynomial F) / 6
  have hε_b : 0 < ε_b := by unfold ε_b; positivity
  obtain ⟨k_body, hk_body, hbody_main⟩ :=
    BoxBase.target_bound_96 d l (e+R) ε_b hd0 hdl hleR heR hdU hε_b
  let k : ℝ := min (min k_tail (k_body / 2)) (1 / 10)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_tail : κ ≤ k_tail := hκk.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_body : κ < k_body := by
    have h1 : κ ≤ k_body / 2 := hκk.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hκ10 : κ ≤ 1 / 10 := hκk.trans (min_le_right _ _)
  obtain ⟨N_body, hN_body⟩ := hbody_main κ hκ0 hκ_body
  filter_upwards [htail_main κ hκ0 hκ_tail, Filter.eventually_ge_atTop (max N_body 100)]
    with n htail_n hn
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
      emp κ n s h (peeled a b w dX n) (piece l e dY R (lam κ n) n) =
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        ∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
          then peeled a b w dX n (TubeSieve.shape X) * piece l e dY R (lam κ n) n (TubeSieve.shape Y)
          else 0 := by
    dsimp only [emp]
    rw [hsing_eq h]
    congr 1
    refine (TubeSieve.mon_sum n (fun X =>
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
      then peeled a b w dX n (typ X) * piece l e dY R (lam κ n) n (typ Y)
      else 0)).trans ?_
    refine Finset.sum_congr rfl fun X _ => ?_
    dsimp only [typ, TubeSieve.shape]
    rw [hy_cut]
    exact if_congr Iff.rfl rfl rfl
  rw [hsum_mon]
  let M_cut : ℝ := 6 * (κ⁻¹ ^ 12) ^ 8
  have hM_pos : 0 < M_cut := by unfold M_cut; positivity
  let f_norm : Multiset ℕ → ℝ := fun m =>
    if (2 : ℝ) ^ m.card ≤ (κ⁻¹ ^ 12) ^ 8 then peeled a b w dX n m / M_cut else 0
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
            piece l e dY R (lam κ n) n (TubeSieve.shape Y)
      else 0
  let tailSum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j) ∧
          (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card
      then peeled a b w dX n (TubeSieve.shape X) *
            piece l e dY R (lam κ n) n (TubeSieve.shape Y)
      else 0
  have hdecomp :
      (∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
        then peeled a b w dX n (TubeSieve.shape X) * piece l e dY R (lam κ n) n (TubeSieve.shape Y)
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
        then |peeled a b w dX n (TubeSieve.shape X) * (2:ℝ)^(TubeSieve.shape Y).card|
        else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
      dsimp only
      have hcut_eq : TubeSieve.cutoff κ n = y0 := hy_cut
      rw [hcut_eq]
      split
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity :
          0 ≤ (2:ℝ)^(TubeSieve.shape (Polynomial.C (s:F) * X + h)).card)]
        exact mul_le_mul_of_nonneg_left (piece_bound l e dY R (lam κ n) n hl he (hlam κ n)
          hRd _) (abs_nonneg _)
      · rw [abs_zero]
    exact (mul_le_mul_of_nonneg_left h1 hpre_nn).trans (htail_n s h hh0)
  have hh_vec : h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ OddGoldbach.vectors n :=
    OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh_degLT)
  let W := fun D : Polynomial F => mark l e dY R (lam κ n) n Polynomial.natDegree (FqtShort.pr D)
  have hW : ∀ D, |W D| ≤ 1 := fun D =>
    mark_bound l e dY R (lam κ n) n hl he (hlam κ n) _ (FqtShort.pr D)
  have hbody_eq : bodySum = M_cut * BoxBase.targetRealSum W d l (e+R) y0 n (s : F) h f_norm := by
    have h1 : bodySum = M_cut * ∑ X ∈ OddGoldbach.monics n,
        let Y := DswLeastPrime.dswG (s : F) h X
        if DswCartierPellet.dswRough y0 (X * Y) ∧
            (∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ))
        then f_norm (DswLeastPrime.degType X) *
              piece l e dY R (lam κ n) n (DswLeastPrime.degType Y)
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
          piece l e dY R (lam κ n) n
            ((UniqueFactorizationMonoid.normalizedFactors (Polynomial.C (s : F) * X + h)).map Polynomial.natDegree)
        · apply @ite_eq_left
          exact ⟨hGmon.1, hGmon.2, hrough_iff.mp hr⟩
        by_cases hex : ∃ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
            (j : ℝ) < d * (n : ℝ)
        · simp only [hr, hex, and_self, ↓reduceIte]
          exact mul_assoc _ _ _
        · simp only [hex, and_false, ↓reduceIte, mul_zero]
          have hno : ∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree,
              dX * (n : ℝ) < (j : ℝ) := by
            intro j hj
            exact (mul_lt_mul_of_pos_right hXd hn_pos).trans_le
              (le_of_not_gt (fun hlt => hex ⟨j, hj, hlt⟩))
          have hf0 : f_norm ((UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree) = 0 := by
            dsimp only [f_norm, peeled]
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
    unfold BoxBase.targetRealSum
    congr 1
    refine Finset.sum_congr rfl fun X hX => ?_
    dsimp only
    split
    next hc =>
      have hGmon := OddGoldbach.mem_monics.mp (DswLeastPrime.G_mem_monics hh_vec hX)
      have hYsq : Squarefree (DswLeastPrime.dswG (s : F) h X) :=
        (squarefree_mul_iff.mp hc.1.1).2.2
      exact congrArg (fun z => f_norm (DswLeastPrime.degType X) * z)
        (piece_eq_Z_real hp hn1 l e dY R (lam κ n) hRd hGmon.1 hGmon.2 hYsq)
    next => rfl
  set B_val : ℝ := (ε_b * (κ ^ 12) ^ 8) * (OddCarrier.𝓺 : ℝ) ^ n *
      (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h
  have hbody_abs : |bodySum| ≤ M_cut * B_val := by
    rw [hbody_eq, abs_mul, abs_of_pos hM_pos]
    exact mul_le_mul_of_nonneg_left
      (hN_body n hn_body (s : F) s.ne_zero h hh0 hh_vec f_norm hf_norm W hW) hM_pos.le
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

end BoxSingle
