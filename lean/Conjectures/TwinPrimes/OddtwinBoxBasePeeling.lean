import Conjectures.TwinPrimes.OddtwinBoxBasePeeling.Mark
import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable.Body
/- Adapted from OddtwinEightBoxSecondVariable.Body. -/
open Polynomial Finset UniqueFactorizationMonoid FqtShort TubeSieve
open scoped Classical
set_option maxHeartbeats 4000000 in
theorem Conjectures.TwinPrimes.OddtwinBoxBasePeeling : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    let R := min ((1-2*e)/6) (199/100*dY)
    let dX := min l (1-2*e-2*R) - 1/10000
    let refl := 17 ≤ 50*l ∧ 0 < 2*a+3*l-2 ∧ 0 < 4*a+3*l-3 ∧ 0 < 9*a+2*l-5 ∧ 0 < 1-3*b+2*l
    ¬ (e ≤ dY ∨ refl) →
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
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
    let mass := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) => ∑ x ∈ U, wt n m x
    let valid := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Ico l e
    let T0 := fun (n : ℕ) (m : Multiset ℕ) =>
      ∑ U : Finset ↥(labels m), if valid n m U then
        (mass n m U-c) * (-1:ℝ)^Uᶜ.card else 0
    let X := fun n : ℕ => Zc n c (Set.Ico a b)
    let raw := fun (n : ℕ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m), if mass n m S ∈ Set.Ico a b then
        (mass n m S-c) * (-1:ℝ)^S.card else 0
    let changed := fun (n : ℕ) (m : Multiset ℕ) => X n m - w * raw n m
    let cut := fun n : ℕ => minGe n dX (changed n)
    vanish (fun κ n s h => emp κ n s h (changed n) (T0 n) - emp κ n s h (cut n) (T0 n))) := by
  classical
  intro F _ _ h2ne knots i j hi hj a b l e c dY R dX refl _ w hw hw1 q sing enc good labels wt Z Zc y typ emp vanish minGe mass valid T0 X raw changed cut ε hε
  have hj' : j < 4 := by omega
  have bounds (z : ℕ) (hz : z < 4) :
      let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
      let a := knots[z]?.getD 0
      let b := knots[z+1]?.getD 0
      0 < a ∧ a < b ∧ b < 1/2 ∧ b ≤ 475/1000 ∧ 240/1000 ≤ a := by
    interval_cases z <;> norm_num
  obtain ⟨ha,hab,hb,hb',_⟩ : 0 < a ∧ a < b ∧ b < 1/2 ∧ b ≤ 475/1000 ∧ 240/1000 ≤ a := bounds i hi
  obtain ⟨hl,hle,he,he',hl'⟩ : 0 < l ∧ l < e ∧ e < 1/2 ∧ e ≤ 475/1000 ∧ 240/1000 ≤ l := bounds j hj'
  have hdY : 0 < dY := by unfold dY; rw [sub_pos,lt_min_iff]; constructor <;> linarith
  have hR : 0 < R := by unfold R; rw [lt_min_iff]; constructor <;> linarith
  have hRa : R ≤ (1-2*e)/6 := min_le_left _ _
  have hRb : R ≤ 199/100*dY := min_le_right _ _
  have hsmall : R/2 < dY := by linarith
  have hU : e + R < 1/2 := by linarith
  have hdX : 0 < dX := by unfold dX; rw [sub_pos,lt_min_iff]; constructor <;> linarith
  have hxl : dX < l := by unfold dX; linarith [min_le_left l (1-2*e-2*R)]
  have hxe : dX + 2*e < 1 := by unfold dX; linarith [min_le_right l (1-2*e-2*R)]
  obtain ⟨d,hYd,hd⟩ := exists_between
    (show dX < min l (1-2*e) from lt_min hxl (by linarith))
  have hd0 := hdX.trans hYd
  have hdl : d < l := (lt_min_iff.mp hd).1
  have hdU : d + 2*e < 1 := by linarith [(lt_min_iff.mp hd).2]
  let peeled := fun (n : ℕ) (m : Multiset ℕ) => changed n m - cut n m
  have emp_eq (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
      emp κ n s h (changed n) (T0 n) - emp κ n s h (cut n) (T0 n) =
      emp κ n s h (peeled n) (T0 n) := by
    unfold emp
    rw [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [peeled]
    split <;> ring
  have hpeel_bound : ∀ n m, |peeled n m| ≤ 6 * (2 : ℝ)^m.card := fun n m => by
    dsimp only [peeled,cut,minGe]
    split
    · rw [sub_self, abs_zero]; positivity
    · rw [sub_zero]
      have hx : |X n m| ≤ (2:ℝ)^m.card := by
        have hx : X n m = PeelingBase.Xb a b n m := by
          refine Finset.sum_congr rfl fun S _ => ?_
          dsimp only [PeelingBase.mass,PeelingBase.wt,wt,c]
          by_cases ht : (∑ x ∈ S, (x.1.1:ℝ)/n) ∈ Set.Ico a b
          · simp only [ht, ↓reduceIte]
            all_goals first | rfl | symm; apply @ite_eq_left; exact ht
          · simp only [ht, ↓reduceIte]
            all_goals first | rfl | symm; apply @ite_eq_right; exact ht
        rw [hx]
        exact PeelingBase.Xb_le ha hb n m
      have hr : |raw n m| ≤ (2:ℝ)^m.card := PeelingBase.rawB_le ha hb n m
      unfold changed
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hw]
      have h := mul_le_of_le_one_left (abs_nonneg (raw n m)) hw1
      linarith [abs_nonneg (X n m)]
  have hZ_bound : ∀ n m, |T0 n m| ≤ (2:ℝ)^m.card := PeelingBase.T_le hl he dY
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
  obtain ⟨k_tail, hk_tail, htail_main⟩ :=
    OddtwinEightTail.high_omega_tail_vanish (F := F) ho (by norm_num : (0 : ℝ) ≤ 6)
      (f := peeled) (g := fun n => T0 n)
      hpeel_bound (fun n m => hZ_bound n m) (by positivity : 0 < ε / 2)
  let ε_b : ℝ := (ε / 2) * TubeSieve.sing (1 : Polynomial F) / 6
  have hε_b : 0 < ε_b := by unfold ε_b; positivity
  obtain ⟨k_body, hk_body, hbody_main⟩ :=
    PeelingBase.target_real_subband_bound_96 d l e ε_b hd0 hdl hle he hdU hε_b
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
      emp κ n s h (peeled n) (T0 n) =
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        ∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
          then peeled n (TubeSieve.shape X) * T0 n (TubeSieve.shape Y)
          else 0 := by
    dsimp only [emp]
    rw [hsing_eq h]
    congr 1
    refine (TubeSieve.mon_sum n (fun X =>
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
      then peeled n (typ X) * T0 n (typ Y)
      else 0)).trans ?_
    refine Finset.sum_congr rfl fun X _ => ?_
    dsimp only [typ, TubeSieve.shape]
    rw [hy_cut]
    exact if_congr Iff.rfl rfl rfl
  rw [emp_eq,hsum_mon]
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
            T0 n (TubeSieve.shape Y)
      else 0
  let tailSum : ℝ :=
    ∑ X ∈ FqtShort.mon F n,
      let Y := Polynomial.C (s : F) * X + h
      if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
          (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j) ∧
          (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (TubeSieve.shape X).card
      then peeled n (TubeSieve.shape X) *
            T0 n (TubeSieve.shape Y)
      else 0
  have hdecomp :
      (∑ X ∈ FqtShort.mon F n,
        let Y := Polynomial.C (s : F) * X + h
        if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
            (∀ j ∈ TubeSieve.shape X, y0 < j) ∧ (∀ j ∈ TubeSieve.shape Y, y0 < j)
        then peeled n (TubeSieve.shape X) * T0 n (TubeSieve.shape Y)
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
        then |peeled n (TubeSieve.shape X) * T0 n (TubeSieve.shape Y)|
        else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
      dsimp only
      have hcut_eq : TubeSieve.cutoff κ n = y0 := hy_cut
      rw [hcut_eq]
      split_ifs <;> simp
    exact (mul_le_mul_of_nonneg_left h1 hpre_nn).trans (htail_n s h hh0)
  have hh_vec : h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ OddGoldbach.vectors n :=
    OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh_degLT)
  let rho := fun D : Polynomial F => PeelingBase.R l e dY n (DswLeastPrime.degType D)
  have hrho : ∀ D, |rho D| ≤ 1 := fun D => PeelingBase.R_le hl he dY n _
  have hbody_eq : bodySum = M_cut * DswLeastPrime.Weighted.targetRealSum rho d l e y0 n (s:F) h f_norm := by
    unfold bodySum DswLeastPrime.Weighted.targetRealSum
    rw [← EightSecondProof.monics_eq_mon hp n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun X hX => ?_
    have hXm : X.Monic := (OddGoldbach.mem_monics.mp hX).1
    have hY := DswLeastPrime.G_mem_monics hh_vec hX
    have hGmon := OddGoldbach.mem_monics.mp hY
    have hrough_iff := EightSecondProof.dswRough_iff_rough_shape hp (y := y0) (n := n) hXm hGmon.1
    dsimp only
    by_cases hr : DswCartierPellet.dswRough y0 (X * DswLeastPrime.dswG (s:F) h X)
    · trans M_cut * f_norm (DswLeastPrime.degType X) *
        T0 n (DswLeastPrime.degType (DswLeastPrime.dswG (s:F) h X))
      · apply @ite_eq_left
        exact ⟨hGmon.1, hGmon.2, hrough_iff.mp hr⟩
      by_cases hex : ∃ j ∈ DswLeastPrime.degType X, (j : ℝ) < d * (n : ℝ)
      · rw [if_pos ⟨hr,hex⟩,mul_assoc]
        obtain ⟨hsq,hrough⟩ := (DswCartierPellet.dswRough_iff y0 (X * DswLeastPrime.dswG (s:F) h X)).mp hr
        obtain ⟨_,hcop,_,_,hs⟩ := DswLeastPrime.coprime_of_squarefree_mul_affine s.ne_zero hsq
        exact congrArg (fun z => M_cut * (f_norm (DswLeastPrime.degType X) * z))
          (PeelingBase.mark_sum (l:=l) hn1 he hY hs (OddGoldbach.rough_mul.mp hrough).2 hcop dY)
      · have hno : ∀ j ∈ DswLeastPrime.degType X, dX * (n : ℝ) < (j : ℝ) := by
          intro j hj
          exact (mul_lt_mul_of_pos_right hYd hn_pos).trans_le
            (le_of_not_gt (fun hlt => hex ⟨j,hj,hlt⟩))
        have hf0 : f_norm (DswLeastPrime.degType X) = 0 := by
          dsimp only [f_norm, peeled, cut, minGe]
          simp only [if_pos hno,sub_self,zero_div,ite_self]
        rw [if_neg (fun h => hex h.2),hf0,mul_zero,zero_mul]
    · rw [if_neg (fun hc => hr (hrough_iff.mpr hc.2.2)), if_neg (fun hc => hr hc.1),mul_zero]
  set B_val : ℝ := (ε_b * (κ ^ 12) ^ 8) * (OddCarrier.𝓺 : ℝ) ^ n *
    (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h
  have hbody_abs : |bodySum| ≤ M_cut * B_val := by
    rw [hbody_eq,abs_mul,abs_of_pos hM_pos]
    exact mul_le_mul_of_nonneg_left
      (hN_body n hn_body (s:F) s.ne_zero h hh0 hh_vec f_norm hf_norm rho hrho l e le_rfl le_rfl)
      hM_pos.le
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
