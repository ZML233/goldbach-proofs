import Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark.Abel
import Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark.Normalize

open scoped Classical
open Finset Polynomial FqtShort TubeSieve

set_option maxHeartbeats 3000000 in
theorem Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 3],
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
        if t ∈ I then f t * (-1:ℝ)^Sᶜ.card else 0
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let p1 := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
    let peeled := fun (n : ℕ) (m : Multiset ℕ) =>
      if ∃ i : ↥(labels m), wt n m i < 61/200 then
        let T := ∑ S : Finset ↥(labels m),
          let t := ∑ a ∈ S, wt n m a
          if 0<t ∧ t≤79/200 then (-1:ℝ)^S.card else 0
        6*p1 m - (1-(-1:ℝ)^m.card)*(3+T)
      else 0
    let weighted := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f : Multiset ℕ → ℝ) (g : Multiset ℕ → Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ X) (typ Y) else 0
    let side := fun (b : Bool) (n : ℕ) (a : Multiset ℕ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ Set.Ioc 0 (17/50) then
          if decide (∃ i : ↥(labels a), wt n a i ≤ t) = b then t * (-1:ℝ)^Sᶜ.card else 0
        else 0
    vanish (fun κ n s h => weighted κ n s h (peeled n) (side true n))) := by
  classical
  intro F _ _ _ q sing enc good labels wt Z y typ vanish p1 peeled weighted side ε hε
  letI : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  have h2ne : (2 : F) ≠ 0 := by
    intro h2
    have hdiv : 3 ∣ 2 := (CharP.cast_eq_zero_iff F 3 2).mp (by simpa using h2)
    omega
  have ho : Odd (Fintype.card F) := TubeSieve.parity h2ne
  have hs1 : 0 < TubeSieve.sing (1 : Polynomial F) := TubeSieve.sing_pos ho one_ne_zero
  obtain ⟨k_tail,hk_tail,htail_main⟩ := Below.tail_bound (F := F) ho (by positivity : 0 < ε/2)
  let ε_b : ℝ := (ε / 2) * TubeSieve.sing (1 : Polynomial F) / 14
  have hε_b : 0 < ε_b := by unfold ε_b; positivity
  obtain ⟨k_body, hk_body, hbody_main⟩ := Below.abel_bound (61/200) (17/50) ε_b
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε_b
  let k : ℝ := min (min k_tail (k_body / 2)) (1 / 10)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_tail : κ ≤ k_tail := hκk.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_body : κ < k_body := by
    have h1 : κ ≤ k_body / 2 := hκk.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hκ10 : κ ≤ 1 / 10 := hκk.trans (min_le_right _ _)
  obtain ⟨N_body, hN_body⟩ := hbody_main κ hκ0 hκ_body
  filter_upwards [htail_main κ hκ0 hκ_tail, Filter.eventually_ge_atTop (max N_body 100)] with n htail_n hn
  have hn_body : N_body ≤ n := (le_max_left _ _).trans hn
  have hn100 : 100 ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hy_cut : TubeSieve.cutoff κ n = ⌊κ * (n : ℝ)⌋₊ := by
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
  have hh_vec : h - C (1 - (s : F)) * X ^ n ∈ OddGoldbach.vectors n :=
    OddGoldbach.mem_vectors.mpr (Polynomial.mem_degreeLT.mp hh_degLT)
  let M_cut : ℝ := 14 * (κ⁻¹ ^ 12) ^ 8
  have hM_pos : 0 < M_cut := by unfold M_cut; positivity
  let B_val := (ε_b * (κ ^ 12) ^ 8) * (OddCarrier.𝓺 : ℝ)^n *
    (((y0:ℝ)+1)^2 / (n:ℝ)^2) * OddGoldbach.avoid y0 h
  let m := ⌊(17/50:ℝ)*n⌋₊
  let bodySum := M_cut * ∑ t ∈ Icc 1 m, (t:ℝ)/n *
    Below.sumSlice (61/200) y0 n (s:F) h (Below.normPeel κ n) t
  have hsum : weighted κ n s h (peeled n) (side true n) =
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        (bodySum + Below.tailSum κ n s h) := by
    dsimp only [weighted]
    refine (Below.weighted_split hκ0 hn1 s h).trans ?_
    rw [Below.group_sum hn1 s h hh_degLT (Below.normPeel κ n), hy_cut]
  have hbody_abs : |bodySum| ≤ M_cut * B_val := by
    unfold bodySum
    rw [abs_mul, abs_of_pos hM_pos]
    exact mul_le_mul_of_nonneg_left (hN_body n hn_body (s:F) s.ne_zero h hh0 hh_vec
      (Below.normPeel κ n) (Below.normPeel_bound hκ0 n) m (Nat.floor_le (by positivity))) hM_pos.le
  have hbody_le :
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum| ≤ ε / 2 := by
    have hav := EightSecondProof.avoid_le_sing_ratio (p := 3) (by decide) ho hh0 y0
    have hq_eq : (OddCarrier.𝓺 : ℝ) = FqtShort.orderF F := rfl
    have hMB : M_cut * B_val =
        (14 * ε_b) * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by
      unfold M_cut B_val
      rw [hq_eq]
      have hkinv : (κ⁻¹ ^ 12) ^ 8 * (κ ^ 12) ^ 8 = 1 := by
        rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ hκ0.ne', one_pow, one_pow]
      calc
        14 * (κ⁻¹ ^ 12) ^ 8 * (ε_b * (κ ^ 12) ^ 8 * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y0 h)
            = (14 * ε_b) * ((κ⁻¹ ^ 12) ^ 8 * (κ ^ 12) ^ 8) * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by ring
        _ = (14 * ε_b) * FqtShort.orderF F ^ n * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / (n : ℝ) ^ 2 := by rw [hkinv, mul_one]
    calc
      (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * |bodySum|
          ≤ (n : ℝ) ^ 2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) * (M_cut * B_val) :=
            mul_le_mul_of_nonneg_left hbody_abs hpre_nn
      _ = (14 * ε_b) * (((y0 : ℝ) + 1) ^ 2 * OddGoldbach.avoid y0 h) / TubeSieve.sing h := by
            rw [hMB]
            have hqne : FqtShort.orderF F ^ n ≠ 0 := pow_ne_zero _ hq_pos.ne'
            field_simp
      _ ≤ (14 * ε_b) * (TubeSieve.sing h / TubeSieve.sing (1 : Polynomial F)) / TubeSieve.sing h := by
            gcongr
      _ = ε / 2 := by
            unfold ε_b
            field_simp
  have ht := htail_n s h hh0
  rw [hsum, abs_mul, abs_of_nonneg hpre_nn]
  have hmul := mul_le_mul_of_nonneg_left (abs_add_le bodySum (Below.tailSum κ n s h)) hpre_nn
  rw [mul_add] at hmul
  exact hmul.trans ((add_le_add hbody_le ht).trans_eq (add_halves ε))
