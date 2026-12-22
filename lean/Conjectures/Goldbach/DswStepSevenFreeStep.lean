import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation
import Conjectures.Goldbach.DswCubic.ModelDecay

namespace SfsDir
open Hat SubRectSelected Finset EightSecondProof
open DswCubicOT DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned
open scoped Classical
noncomputable section

/-! ## Linearity of `emp` -/

lemma emp_add_left {F : Type} [Field F] [Fintype F] (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g b : Multiset ℕ → ℝ) :
    emp κ n s h (fun m => f m + g m) b = emp κ n s h f b + emp κ n s h g b := by
  unfold emp
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_add_ite, add_mul, zero_add]

lemma emp_add_right {F : Type} [Field F] [Fintype F] (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g b : Multiset ℕ → ℝ) :
    emp κ n s h b (fun m => f m + g m) = emp κ n s h b f + emp κ n s h b g := by
  unfold emp
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_add_ite, zero_add]
  exact if_congr Iff.rfl (mul_add _ _ _) rfl

lemma emp_congr_left {F : Type} [Field F] [Fintype F] (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g b : Multiset ℕ → ℝ) (hfg : f = g) :
    emp κ n s h f b = emp κ n s h g b := by rw [hfg]

/-! ## Directional terminal switch (first half of `SubRectSelected.switch`) -/

def lowSel (φ : ℝ → ℝ) (κ : ℝ) := sel φ (1/2 - κ^256)

def rimSel (φ : ℝ → ℝ) (κ : ℝ) :=
  sel (fun t => if 1/2 - κ^256 < t then φ t else 0) (1/2)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
lemma rimSel_support (φ : ℝ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ)
    (h : rimSel φ κ n m ≠ 0) : ∃ S : Finset ↥(mLabels m),
      1/2 - κ^256 < mass n m S ∧ mass n m S ≤ 1/2 := by
  by_contra hs
  apply h
  unfold rimSel sel
  apply sum_eq_zero
  intro S _
  split
  next ht =>
    dsimp only
    rw [ite_eq_right (show ¬ 1/2 - κ^256 < mass n m S from
      fun hu => hs ⟨S, hu, ht⟩), mul_zero]
  · rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
lemma split_selD (φ : ℝ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) :
    lowSel φ κ n m + rimSel φ κ n m = sel φ (1/2) n m := by
  unfold lowSel rimSel sel
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  have hk : 0 ≤ κ^256 := by positivity
  by_cases hl : mass n m S ≤ 1/2 - κ^256
  · have hu : mass n m S ≤ 1/2 := by linarith
    simp only [hl, hu, not_lt.mpr hl, ↓reduceIte, mul_zero, add_zero]
  · simp only [hl, lt_of_not_ge hl, ↓reduceIte, zero_add]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
lemma split_empD {F : Type} [Field F] [Fintype F] (φ : ℝ → ℝ)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (g : Multiset ℕ → ℝ) :
    emp κ n s h (lowSel φ κ n) g + emp κ n s h (rimSel φ κ n) g =
      emp κ n s h (sel φ (1/2) n) g := by
  unfold emp
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_add_ite, ← add_mul, split_selD, zero_add]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
lemma far_dirD (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g φ : ℝ → ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1) (hp : ∀ t, |φ t| ≤ 1) :
    Vanish (F:=F) (fun κ n s h =>
      dir (κ^512) n s h (lowSel φ κ n) (restricted I g κ n)) := by
  have hq : 3 ≤ Fintype.card F := by
    have h21 : (2 : F) ≠ 1 := by
      intro he
      have h : (1 : F) + 1 = 1 + 0 := by rw [one_add_one_eq_two, add_zero, he]
      exact one_ne_zero (add_left_cancel h)
    have hs : ({(2 : F), 1, 0} : Finset F).card = 3 := by simp [h2, h21]
    rw [← hs]
    exact Finset.card_le_univ _
  have hv := far hq φ hp (restricted I g) (restricted_bound I g hg)
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hkκ => ?_⟩
  filter_upwards [H κ hκ hkκ] with n hn s h hh
  have he (f g : Multiset ℕ → ℝ) :
      emp (κ^512) n s h f g = empiricalPairMeasure F (κ^512) n s h f g :=
    BoxUnsigned.emp_eq _ _ _ _ f g
  have hm (f : Multiset ℕ → ℝ) : model (κ^512) n f = modelMeasure (κ^512) n f := by
    unfold model modelMeasure lambdaWeight
    refine sum_congr ?_ fun _ _ => rfl
    ext a
    simp [roughPartitions, Nat.Partition.restricted, Hat.y, roughCutoff]
  have hs : lowSel φ κ n = unsignedMarkType n (1/2-κ^256) φ := by
    funext m
    unfold lowSel sel unsignedMarkType
    refine sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  unfold dir
  rw [he, hm, hm, hs]
  exact hn s h ((BoxUnsigned.good_iff n s h).mp hh)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
lemma lower_empD (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g φ : ℝ → ℝ) (hI : ∀ t ∈ I, 6/25 ≤ t ∧ t ≤ 9/20)
    (hg : ∀ t ∈ I, |g t| ≤ 1) (hp : ∀ t, |φ t| ≤ 1)
    (hp0 : ∀ t, t < 19/40 → φ t = 0) :
    Vanish (F:=F) (fun κ n s h => emp κ n s h (lowSel φ κ n) (raw I g n)) := by
  have hv := far_dirD F h2 I g φ hg hp
  have hc := cut F h2 I g hI hg (lowSel φ) (fun κ => sel_bound φ hp _)
  intro ε hε
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨k₁, hk₁, H₁⟩ := hv _ h3
  obtain ⟨k₂, hk₂, H₂⟩ := hc _ h3
  obtain ⟨k₃, hk₃, H₃⟩ := model_small I g φ hI hg hp hp0 _ (lt_min h3 zero_lt_one)
  refine ⟨min k₁ (min k₂ k₃), lt_min hk₁ (lt_min hk₂ hk₃), fun κ hκ hkκ => ?_⟩
  obtain ⟨ha, hb⟩ := le_min_iff.mp hkκ
  obtain ⟨hb, hd⟩ := le_min_iff.mp hb
  filter_upwards [H₁ κ hκ ha, H₂ κ hκ hb, H₃ κ hκ hd] with n hn₁ hn₂ hn₃ s h hh
  obtain ⟨hm, _, hl, he⟩ := hn₃
  have hprod : |model (κ^512) n (lowSel φ κ n) * model (κ^512) n (restricted I g κ n)| ≤ ε/3 := by
    rw [abs_mul, he]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm.trans (min_le_right _ _))).trans
      (hl.trans (min_le_left _ _))
  have h₁ := hn₁ s h hh
  unfold dir at h₁
  have h₂ := hn₂ s h hh
  rw [abs_le] at h₁ h₂ hprod ⊢
  constructor <;> linarith only [h₁, h₂, hprod]

-- Directional version of `SubRectSelected.switch`.
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
theorem switchDir (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g φ : ℝ → ℝ) (hI : ∀ t ∈ I, 6/25 ≤ t ∧ t ≤ 9/20)
    (hg : ∀ t ∈ I, |g t| ≤ 1) (hp : ∀ t, |φ t| ≤ 1)
    (hp0 : ∀ t, t < 19/40 → φ t = 0) :
    Vanish (F:=F) (fun κ n s h => emp κ n s h (sel φ (1/2) n) (raw I g n)) := by
  have hr := narrow F h2 (rimSel φ) (raw I g)
    (fun κ => sel_bound (fun t => if 1/2 - κ^256 < t then φ t else 0)
      (fun t => by split; exact hp t; norm_num) (1/2))
    (raw_bound I g hg) (rimSel_support φ)
  have hl := lower_empD F h2 I g φ hI hg hp hp0
  have ha := Hat.van_add hl hr
  simp only [split_empD] at ha
  exact ha

/-! ## Directional general-row version of `SubRow.switched` -/

def termWt (I : Set ℝ) (t : ℝ) : ℝ :=
  if t ≤ 19/40 then 0 else SubRow.selWt I t

lemma selected_diffD (I : Set ℝ) (n : ℕ) (m : Multiset ℕ) :
    sel (SubRow.selWt I) (1/2) n m =
      sel (SubRow.selWt I) (19/40) n m + sel (termWt I) (1/2) n m := by
  unfold sel
  rw [← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : mass n m U ≤ 19/40
  · have h' : mass n m U ≤ 1/2 := h.trans (by norm_num)
    simp only [termWt, ite_eq_left h, ite_eq_left h', mul_zero, add_zero]
  · by_cases h' : mass n m U ≤ 1/2
    · simp only [termWt, ite_eq_right h, ite_eq_left h', zero_add]
    · simp only [ite_eq_right h, ite_eq_right h', add_zero]

lemma center_bdD (t : ℝ) (ht : 6/25 ≤ t ∧ t ≤ 1/2) :
    |SubRow.center t| ≤ 1 := by
  unfold SubRow.center
  split <;> rw [abs_le] <;> constructor <;> linarith only [ht.1, ht.2]

-- `emp (marks I) (B 1 J)` vanishes for a general row set `J ⊆ [1/3, e]`, `1/3 < e`.
set_option maxHeartbeats 1200000 in
theorem switchedDir (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (J : Set ℝ) (e : ℝ) (hJ : ∀ t ∈ J, 1/3 ≤ t ∧ t ≤ e) (he3 : 1/3 < e) (he4 : e ≤ 42/100)
    (I : Set ℝ) (d : ℝ) (hd : 0 < d) (h4 : 4*d < 1+1/3) (hde : d + 2*e < 1)
    (hI : ∀ t ∈ I, 6/25 ≤ t ∧ t ≤ 1/2)
    (hm : ∀ n : ℕ, 0<n → ∀ m : Multiset ℕ, m.sum=n →
      (∀ j∈m, d ≤ (j:ℝ)/n) → SubRow.marks I n m = sel (SubRow.selWt I) (1/2) n m) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (SubRow.marks I n) (SubCompress.B 1 J n)) := by
  have hin : SubCompress.Inside J := by
    intro t ht
    constructor <;> linarith only [(hJ t ht).1, (hJ t ht).2, he4]
  have hp : ∀ t, |SubRow.selWt I t| ≤ 1 := by
    intro t
    unfold SubRow.selWt
    split
    next ht => exact center_bdD t (hI t ht)
    next => norm_num
  let z := sel (SubRow.selWt I) (1/2)
  let r := fun n m => SubRow.marks I n m - z n m
  have hr : ∀ n m, |r n m| ≤ 6*(8:ℝ)^m.card := by
    intro n m
    refine (abs_sub _ _).trans ?_
    have hu := raw_bound I SubRow.center (fun t ht => center_bdD t (hI t ht)) n m
    have hv := sel_bound (SubRow.selWt I) hp (1/2) n m
    have hw : (2:ℝ)^m.card ≤ (8:ℝ)^m.card :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    unfold SubRow.marks z
    linarith only [hu,hv,hw,abs_nonneg (raw I SubRow.center n m)]
  have hz : Vanish (F := F) (fun κ n s h => emp κ n s h (r n) (SubCompress.B 1 J n)) :=
    SubCompress.peel_rect F h2 1 one_pos J hin d (1/3) e hd (by norm_num) he3 hde h4
      hJ r hr (fun n hn m hs hmin => sub_eq_zero.mpr (hm n hn m hs hmin))
  have hl : Vanish (F := F) (fun κ n s h =>
      emp κ n s h (sel (SubRow.selWt I) (19/40) n) (SubCompress.B 1 J n)) :=
    SubCompress.swap_rect F h2 1 one_pos J hin _ hp
  have hJ' : ∀ t ∈ J, 6/25 ≤ t ∧ t ≤ 9/20 := fun t ht =>
    ⟨by linarith only [(hJ t ht).1], by linarith only [(hJ t ht).2, he4]⟩
  have hw : ∀ t ∈ J, |SubCompress.w 1 t| ≤ 1 := fun t ht =>
    SubCompress.w_bound 1 one_pos t ⟨by linarith only [(hJ t ht).1],
      by linarith only [(hJ t ht).2, he4]⟩
  have htw : ∀ t, |termWt I t| ≤ 1 := by
    intro t
    unfold termWt
    split
    · norm_num
    · exact hp t
  have ht : Vanish (F := F) (fun κ n s h =>
      emp κ n s h (sel (termWt I) (1/2) n) (SubCompress.B 1 J n)) :=
    switchDir F h2 J (SubCompress.w 1) (termWt I) hJ' hw htw
      (fun _ ht => ite_eq_left ht.le)
  have hsum := Hat.van_add hz (Hat.van_add hl ht)
  intro ε hε
  obtain ⟨k, hk, H⟩ := hsum ε hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn s h hh
  have heq : SubRow.marks I n = fun m => r n m +
      (sel (SubRow.selWt I) (19/40) n m + sel (termWt I) (1/2) n m) := by
    funext m
    rw [← selected_diffD]
    unfold r z
    ring
  rw [heq, emp_add_left, emp_add_left]
  exact hn s h hh

end
end SfsDir

namespace SfsDir
open Hat SubRectSelected
open OddTwin Conjectures.Goldbach.DswProp26Bridge OddtwinTerminalStripProof

set_option maxHeartbeats 4000000 in
theorem rectangleDir (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I J : Set ℝ) (u w : ℝ → ℝ)
    (hI : ∀ x ∈ I, 46/125 ≤ x ∧ x ≤ 1/2)
    (hJ : ∀ x ∈ J, 19/40 ≤ x ∧ x ≤ 1/2)
    (hwI : ∀ x ∈ I, |u x| ≤ 1) (hwJ : ∀ x ∈ J, |w x| ≤ 1) :
    Hat.Vanish (F := F) (fun κ n s h =>
      Hat.emp κ n s h (SubRectSelected.raw J w n) (SubRectSelected.raw I u n)) := by
  classical
  let q : ℝ := Fintype.card F
  let p : ℕ := ringChar F
  haveI : CharP F p := inferInstance
  have hp_pos : 0 < p := by
    have hfin : p ≠ 0 := by
      intro h0
      have hcard_pos : 0 < Fintype.card F := Fintype.card_pos
      have hcast : ((Fintype.card F : ℕ) : F) = 0 := by
        have hord : addOrderOf (1 : F) ∣ Fintype.card F := addOrderOf_dvd_card
        have h1 : addOrderOf (1 : F) • (1 : F) = 0 := addOrderOf_nsmul_eq_zero 1
        obtain ⟨k, hk⟩ := hord
        rw [← nsmul_one, hk, mul_nsmul, h1, smul_zero]
      have hdvd : p ∣ Fintype.card F := (ringChar.spec F (Fintype.card F)).mp hcast
      rw [h0, zero_dvd_iff] at hdvd
      omega
    omega
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_pos.ne'
  have hp_ne2 : p ≠ 2 := by
    intro h
    apply h2
    have hcast : ((p : ℕ) : F) = 0 := ringChar.Nat.cast_ringChar
    rw [h] at hcast
    simpa using hcast
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hq3_nat : 3 ≤ Fintype.card F := by
    have hp_dvd : p ∣ Fintype.card F := by
      have hord : addOrderOf (1 : F) = p := CharP.eq F (CharP.addOrderOf_one F) inferInstance
      rw [← hord]
      exact addOrderOf_dvd_card
    exact hp3.trans (Nat.le_of_dvd Fintype.card_pos hp_dvd)
  have hq2 : 2 < Fintype.card F := by omega
  have hs1_pos : 0 < singularSeries F 1 := singularSeries_pos F hq2 one_ne_zero
  intro ε hε
  have hJ' (x : ℝ) (hx : x ∈ J) : 46/125 ≤ x ∧ x ≤ 1/2 :=
    ⟨le_trans (by norm_num) (hJ x hx).1, (hJ x hx).2⟩
  obtain ⟨k₁, hk₁, mod₁⟩ := model_bound J w hJ' hwJ
    (ε := Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨k₂, hk₂, mod₂⟩ := model_bound I u hI hwI
    (ε := Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨k_e, hk_e, hemp_ev⟩ := emp_bound F p hp3 J I w u hJ hI hwJ hwI
    (ε := (ε / 2) * singularSeries F 1) (by positivity)
  refine ⟨min (min k₁ k₂) (min k_e (1 / 2)), by positivity, fun κ hκ0 hκle => ?_⟩
  obtain ⟨hk₁₂, hkehalf⟩ := le_min_iff.mp hκle
  obtain ⟨hk₁', hk₂'⟩ := le_min_iff.mp hk₁₂
  obtain ⟨hκ_e, hκ_half⟩ := le_min_iff.mp hkehalf
  filter_upwards [mod₁ κ hκ0 hk₁', mod₂ κ hκ0 hk₂', hemp_ev κ hκ0 hκ_e,
    Filter.eventually_ge_atTop (4 : ℕ)] with n hm₁ hm₂ hemp hn4
  intro s h hgood
  obtain ⟨hh_ne, hh_deg⟩ := hgood
  have hh_V : h - Polynomial.C (1 - (s : F)) * Polynomial.X ^ n ∈ dswV F n := mem_dswV_iff.mpr hh_deg
  have hy_eq : Hat.y κ n = ⌊κ * (n : ℝ)⌋₊ := by
    dsimp only [Hat.y]
    apply min_eq_left
    have h1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : κ * (n : ℝ) ≤ (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      nlinarith
    exact_mod_cast (show (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith)
  -- Identify `Hat.sing h` with `singularSeries F h`.
  have hsing_eq : Hat.sing h = singularSeries F h := by
    dsimp only [Hat.sing, singularSeries]
    refine tprod_congr fun π => ?_
    dsimp only [singularLocalFactor, polyNorm]
    rw [if_neg π.property.1.ne_zero, Nat.cast_pow]
  have hsing_pos : 0 < Hat.sing h := hsing_eq ▸ singularSeries_pos F hq2 hh_ne
  let f := OddtwinTerminalStripProof.mark n J w
  let g := OddtwinTerminalStripProof.mark n I u
  have hmod₁ : |Hat.model κ n f| ≤ Real.sqrt (ε / 2) := hm₁
  have hmod₂ : |Hat.model κ n g| ≤ Real.sqrt (ε / 2) := hm₂
  have hmod : |Hat.model κ n f * Hat.model κ n g| ≤ ε / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hmod₁ hmod₂ (abs_nonneg _) (by positivity)).trans_eq
      (by rw [← sq, Real.sq_sqrt (by positivity)])
  let y₀ := ⌊κ * (n : ℝ)⌋₊
  let raw := fun (s₀ : F) (h₀ : Polynomial F) (u v : Multiset ℕ → ℝ) =>
    ∑ P ∈ dswM F n,
      let G := Polynomial.C s₀ * P + h₀
      if dswRough F y₀ (P * G) then u (Hat.typ P) * v (Hat.typ G) else 0
  let R := fun h₀ : Polynomial F =>
    (ε / 2) * singularSeries F 1 * q ^ n * ((y₀ : ℝ) + 1) ^ 2 * dswDensity F y₀ h₀ / (n : ℝ)^2
  have hraw (s₀ : Fˣ) (h₀ : Polynomial F) (hne : h₀ ≠ 0)
      (hv : h₀ - Polynomial.C (1 - (s₀ : F)) * Polynomial.X ^ n ∈ dswV F n) :
      |raw s₀ h₀ f g| ≤ R h₀ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    dsimp only [raw]
    simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_mul, Complex.ofReal_zero]
    exact hemp s₀ h₀ hne hv
  have hraw₁ := hraw s h hh_ne hh_V
  have scale (u v : Multiset ℕ → ℝ) (hraw' : |raw s h u v| ≤ R h) :
      |Hat.emp κ n s h u v| ≤ ε / 2 := by
    have hemp_sum_eq :
        (∑ x : Fin n → F,
          let X := Hat.enc n x
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ Hat.typ X, Hat.y κ n < j) ∧ (∀ j ∈ Hat.typ Y, Hat.y κ n < j)
          then u (Hat.typ X) * v (Hat.typ Y) else 0) = raw s h u v := by
      unfold raw y₀
      refine Finset.sum_bij (fun x _ => Hat.enc n x)
        (fun x _ => Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun _ _ _ _ heq => enc_inj n heq)
        (fun Fp hFp => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hFp
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
          exact ⟨x, Finset.mem_univ _, rfl⟩)
        (fun x _ => ?_)
      have hXm : Hat.enc n x ∈ OddTwin.M F n :=
        mem_dswM_iff.mp (Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, rfl⟩)
      have hYm : Polynomial.C (s : F) * Hat.enc n x + h ∈ OddTwin.M F n := affine_mem_M hh_V hXm
      have hcond :
          ((Polynomial.C (s : F) * Hat.enc n x + h).Monic ∧
            (Polynomial.C (s : F) * Hat.enc n x + h).natDegree = n ∧
            Squarefree (Hat.enc n x * (Polynomial.C (s : F) * Hat.enc n x + h)) ∧
            (∀ j ∈ Hat.typ (Hat.enc n x), Hat.y κ n < j) ∧
            (∀ j ∈ Hat.typ (Polynomial.C (s : F) * Hat.enc n x + h), Hat.y κ n < j)) ↔
          dswRough F ⌊κ * (n : ℝ)⌋₊ (Hat.enc n x * (Polynomial.C (s : F) * Hat.enc n x + h)) := by
        rw [hy_eq]
        constructor
        · intro hc; exact (rough_iff_typ hXm.1 hYm.1).mp hc.2.2
        · intro hr; exact ⟨hYm.1, hYm.2, (rough_iff_typ hXm.1 hYm.1).mpr hr⟩
      by_cases hr : dswRough F ⌊κ * (n : ℝ)⌋₊ (Hat.enc n x * (Polynomial.C (s : F) * Hat.enc n x + h))
      · rw [if_pos (hcond.mpr hr), if_pos hr]
      · rw [if_neg (fun hc => hr (hcond.mp hc)), if_neg hr]
    have hemp_abs := hraw'
    rw [← hemp_sum_eq] at hemp_abs
    dsimp only [Hat.emp]
    have hq_pos : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
    have hscale_pos : 0 < (n : ℝ) ^ 2 / (q ^ n * Hat.sing h) := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    rw [abs_mul, abs_of_pos hscale_pos]
    have hdens := density_mul_y_succ_sq_le hq3_nat ⌊κ * (n : ℝ)⌋₊ hh_ne
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    calc
      (n : ℝ) ^ 2 / (q ^ n * Hat.sing h) *
          |∑ x : Fin n → F, _|
        ≤ (n : ℝ) ^ 2 / (q ^ n * Hat.sing h) *
            ((ε / 2) * singularSeries F 1 * q ^ n * ((⌊κ * (n : ℝ)⌋₊ : ℝ) + 1) ^ 2 *
              dswDensity F ⌊κ * (n : ℝ)⌋₊ h / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hemp_abs hscale_pos.le
      _ = ((ε / 2) * singularSeries F 1 / Hat.sing h) *
            (((⌊κ * (n : ℝ)⌋₊ : ℝ) + 1) ^ 2 * dswDensity F ⌊κ * (n : ℝ)⌋₊ h) := by
          field_simp [hn_ne, (pow_pos hq_pos n).ne', hsing_pos.ne']
      _ ≤ ((ε / 2) * singularSeries F 1 / Hat.sing h) *
            ((singularSeries F 1)⁻¹ * singularSeries F h) :=
          mul_le_mul_of_nonneg_left hdens (by positivity)
      _ = ε / 2 := by
          rw [← hsing_eq]
          field_simp [hs1_pos.ne', hsing_pos.ne']
  have he₁ := scale f g hraw₁
  change |Hat.emp κ n s h f g| ≤ ε
  linarith only [he₁, abs_nonneg (Hat.emp κ n s h f g), hε]

end SfsDir

namespace SfsGrid
open SubCompress
open Hat SubRectSelected Finset EightSecondProof
open scoped Classical
noncomputable section

lemma mass_lowerD (n : ℕ) (m : Multiset ℕ) (d : ℝ)
    (hmin : ∀ j ∈ m, d ≤ (j : ℝ) / n) (S : Finset ↥(mLabels m)) :
    (S.card : ℝ) * d ≤ mass n m S := by
  calc
    _ = ∑ _x ∈ S, d := by rw [sum_const, nsmul_eq_mul]
    _ ≤ mass n m S := by
      unfold mass
      refine sum_le_sum fun x _ => ?_
      exact hmin x.1.1 (Multiset.count_pos.mp
        ((Nat.zero_le _).trans_lt ((mem_mLabels m x.1).mp x.2)))

lemma one_of_pos_massD (n : ℕ) (m : Multiset ℕ) (d : ℝ) (hd : 0 < d)
    (hmin : ∀ j ∈ m, d ≤ (j : ℝ) / n) (S : Finset ↥(mLabels m))
    (hpos : 0 < mass n m S) (hlt : mass n m S < 2*d) : S.card = 1 := by
  have hlt' : (S.card : ℝ) < 2 :=
    (mul_lt_mul_iff_left₀ hd).mp ((mass_lowerD n m d hmin S).trans_lt hlt)
  have htwo : S.card < 2 := by exact_mod_cast hlt'
  have hne : S.card ≠ 0 := by
    intro h
    rw [card_eq_zero.mp h] at hpos
    simp [mass] at hpos
  omega

lemma short_zeroD (c : ℝ) (I : Set ℝ) (hi : Inside I)
    (d : ℝ) (hd : 0 < d) (hI : ∀ t ∈ I, t < d)
    (n : ℕ) (m : Multiset ℕ) (hmin : ∀ j ∈ m, d ≤ (j : ℝ) / n) :
    B c I n m = 0 := by
  unfold B raw
  apply sum_eq_zero
  intro S _
  apply ite_eq_right
  intro hs
  have hpos : 0 < mass n m S :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 6/25) (hi _ hs).1
  have hlt := hI _ hs
  have hone := one_of_pos_massD n m d hd hmin S hpos (by linarith only [hd, hlt])
  have hbound := mass_lowerD n m d hmin S
  rw [hone, Nat.cast_one, one_mul] at hbound
  exact (not_lt.mpr hbound) hlt

def testRectD (c : ℝ) (I : Set ℝ) (t : ℝ) := if t ∈ I then w c t else 0

lemma testRect_boundD (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I) (t : ℝ) :
    |testRectD c I t| ≤ 1 := by
  unfold testRectD
  split
  next ht => exact rect_w_bound c hc I hi _ ht
  next => norm_num

set_option maxHeartbeats 600000 in
lemma long_eqD (c : ℝ) (I : Set ℝ) (hi : Inside I) (d : ℝ) (hd : 0 < d)
    (hd4 : 1/4 < d) (hI : ∀ t ∈ I, 1-2*d < t)
    (n : ℕ) (hn : 0 < n) (m : Multiset ℕ) (hm : m.sum = n)
    (hmin : ∀ j ∈ m, d ≤ (j : ℝ) / n) :
    B c I n m = sel (testRectD c I) (19/40) n m := by
  unfold B raw sel
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : mass n m S ∈ I
  · have htotal : mass n m Sᶜ + mass n m S = 1 := by
      unfold mass
      rw [sum_compl_add_sum]
      exact DswCubicOT.RoughDiscrepancy.sum_partWeight hn hm
    obtain ⟨hlo, hhi⟩ := hi _ hS
    have hlow := hI _ hS
    have hmid : mass n m S ≤ 19/40 := by linarith only [hhi]
    have h₁ := one_of_pos_massD n m d hd hmin S
      (by linarith only [hlo]) (by linarith only [hhi, hd4])
    have h₂ := one_of_pos_massD n m d hd hmin Sᶜ
      (by linarith only [htotal, hhi]) (by linarith only [htotal, hlow])
    rw [ite_eq_left hS, ite_eq_left hmid, testRectD, ite_eq_left hS, h₁, h₂, mul_comm]
  · simp only [testRectD, ite_eq_right hS, mul_zero, ite_self]

lemma raw_eightD (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I)
    (n : ℕ) (m : Multiset ℕ) : |B c I n m| ≤ (8:ℝ)^m.card :=
  (raw_bound I (w c) (rect_w_bound c hc I hi) n m).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

lemma thin_modelD (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, |model κ n (B c I n)| ≤ ε := by
  have hI : ∀ t ∈ I, 1/5 ≤ t ∧ t ≤ 21/40 := fun t ht =>
    ⟨le_trans (by norm_num : (1:ℝ)/5 ≤ 6/25) (hi t ht).1, (hi t ht).2.trans (by norm_num)⟩
  have hw : ∀ t ∈ I, |w c t| ≤ 1 := fun t ht =>
    w_bound c hc t ⟨le_trans (by norm_num : (0:ℝ) ≤ 6/25) (hi t ht).1,
      (hi t ht).2.trans (by norm_num)⟩
  obtain ⟨k, hk, H⟩ := OddtwinHalfOddPeelingProof.model_bound_wide I (w c) hI hw hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn
  have he : B c I n = OddtwinHalfOddPeelingProof.mark n I (w c) := by
    funext m
    unfold B SubRectSelected.raw OddtwinHalfOddPeelingProof.mark
    refine sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  rw [he]
  exact hn

lemma gate_model_leD (I : Set ℝ) (hi : Inside I) (κ : ℝ) (n : ℕ) :
    |model κ n (SubCompress.gate I n)| ≤ |model κ n (SubCompress.major I n)| := by
  refine le_trans ?_ (le_abs_self _)
  unfold model
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have hp : 0 ≤ (n:ℝ) * ∏ j ∈ p.parts.toFinset,
      ((j:ℝ)^(p.parts.count j) * ((p.parts.count j).factorial:ℝ))⁻¹ := by positivity
  have hg : 0 ≤ SubCompress.gate I n p.parts :=
    (abs_nonneg _).trans (cut_le_gate 1 one_pos I hi n p.parts)
  rw [abs_mul, abs_of_nonneg hp, abs_of_nonneg hg]
  exact mul_le_mul_of_nonneg_left (gate_le_major I n p.parts) hp

lemma transfer_majorD {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (I J : Set ℝ) (hi : Inside I) (hj : Inside J)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (hh : good n s h) :
    |emp κ n s h (SubCompress.piece c I n) (cut c J n)| ≤
      emp κ n s h (SubCompress.major I n) (SubCompress.gate J n) := by
  have hsing : 0 < Hat.sing h := by
    change 0 < TubeSieve.series h
    rw [TubeSieve.series_eq]
    exact TubeSieve.sing_pos (TubeSieve.parity h2) hh.1
  have hpre : 0 ≤ (n:ℝ)^2 / ((Fintype.card F : ℝ)^n * Hat.sing h) := by positivity
  unfold emp
  rw [abs_mul, abs_of_nonneg hpre]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hpre
  refine sum_le_sum fun x _ => ?_
  dsimp only
  split
  · rw [abs_mul]
    have hp := piece_le_major c hc I hi n (Hat.typ (Hat.enc n x))
    exact mul_le_mul hp (cut_le_gate c hc J hj n _) (abs_nonneg _)
      ((abs_nonneg _).trans hp)
  · exact abs_zero.le

lemma thin_errorD {x y z u v M ε : ℝ}
    (hx : |x - y| ≤ ε/3) (hy : |y| ≤ z) (hz : |z - u| ≤ ε/3)
    (hu : |u| ≤ M) (hv : |v| ≤ ε/3) : |x - v| ≤ M + ε := by
  rw [abs_le] at hx hy hz hu hv ⊢
  constructor <;> linarith only [hx, hy, hz, hu, hv]

set_option maxHeartbeats 1000000 in
lemma thin_dirD (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (I J : Set ℝ) (hi : Inside I) (hj : Inside J)
    (R : ℝ) (hR : 0 ≤ R)
    (hI : ∀ κ : ℝ, 0 < κ → ∀ᶠ n in Filter.atTop, |model κ n (SubCompress.major I n)| ≤ R)
    (hJ : ∀ κ : ℝ, 0 < κ → ∀ᶠ n in Filter.atTop, |model κ n (SubCompress.major J n)| ≤ R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) h, good n s h →
        |dir κ n s h (B c I n) (B c J n)| ≤ R^2 + ε := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨k₁, hk₁, h₁⟩ := transfer F h2 c hc I J hi hj _ he
  obtain ⟨k₂, hk₂, h₂⟩ := SubCompress.positive F h2 I J hi hj _ he
  obtain ⟨k₃, hk₃, h₃⟩ := thin_modelD c hc I hi _ he
  obtain ⟨k₄, hk₄, h₄⟩ := thin_modelD c hc J hj 1 one_pos
  refine ⟨min (min k₁ k₂) (min k₃ k₄), lt_min (lt_min hk₁ hk₂) (lt_min hk₃ hk₄),
    fun κ hκ hκk => ?_⟩
  obtain ⟨hu, hv⟩ := le_min_iff.mp hκk
  obtain ⟨hu₁, hu₂⟩ := le_min_iff.mp hu
  obtain ⟨hv₁, hv₂⟩ := le_min_iff.mp hv
  filter_upwards [h₁ κ hκ hu₁, h₂ κ hκ hu₂, h₃ κ hκ hv₁, h₄ κ hκ hv₂,
    hI κ hκ, hJ κ hκ] with n ht hp hbi hbj hmi hmj
  intro s h hh
  have hmain : |model κ n (SubCompress.major I n) * model κ n (SubCompress.gate J n)| ≤ R^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hmi ((gate_model_leD J hj κ n).trans hmj) (abs_nonneg _) hR
  have herr : |model κ n (B c I n) * model κ n (B c J n)| ≤ ε/3 := by
    rw [abs_mul]
    exact (mul_le_mul hbi hbj (abs_nonneg _) he.le).trans_eq (mul_one _)
  have hpos := hp s h hh
  unfold dir at hpos ⊢
  exact thin_errorD (ht s h hh) (transfer_majorD h2 c hc I J hi hj κ n s h hh)
    hpos hmain herr


/-! ## Directional grid: `pd c I J = dir (B c I) (B c J)` -/

def pd {F : Type} [Field F] [Fintype F] (c : ℝ) (I J : Set ℝ)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  dir κ n s h (B c I n) (B c J n)

lemma B_split (c : ℝ) (J : Set ℝ) (p : ℝ) (n : ℕ) :
    B c J n = fun m => B c (J ∩ Set.Iio p) n m + B c (J ∩ Set.Ici p) n m := by
  funext m
  unfold B raw
  rw [← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases ht : mass n m U < p
  · simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, ht, not_le.mpr ht,
      and_true, and_false, ↓reduceIte, add_zero]
  · simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, ht, le_of_not_gt ht,
      and_true, and_false, ↓reduceIte, zero_add]

lemma dir_add_right {F : Type} [Field F] [Fintype F] (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g t : Multiset ℕ → ℝ) :
    dir κ n s h f (fun m => g m + t m) = dir κ n s h f g + dir κ n s h f t := by
  have hm : model κ n (fun m => g m + t m) = model κ n g + model κ n t := by
    unfold model
    simp only [mul_add, sum_add_distrib]
  have hr : emp κ n s h f (fun m => g m + t m) = emp κ n s h f g + emp κ n s h f t := by
    unfold emp
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    dsimp only
    rw [ite_add_ite, zero_add]
    exact if_congr Iff.rfl (mul_add _ _ _) rfl
  unfold dir
  rw [hr, hm]
  ring

lemma dir_add_left {F : Type} [Field F] [Fintype F] (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g t : Multiset ℕ → ℝ) :
    dir κ n s h (fun m => g m + t m) f = dir κ n s h g f + dir κ n s h t f := by
  have hm : model κ n (fun m => g m + t m) = model κ n g + model κ n t := by
    unfold model
    simp only [mul_add, sum_add_distrib]
  have hl : emp κ n s h (fun m => g m + t m) f = emp κ n s h g f + emp κ n s h t f := by
    unfold emp
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun _ _ => ?_
    dsimp only
    rw [ite_add_ite, add_mul, zero_add]
  unfold dir
  rw [hl, hm]
  ring

lemma pd_split2 {F : Type} [Field F] [Fintype F] (c : ℝ) (I J : Set ℝ) (p κ : ℝ) (n : ℕ)
    (s : Fˣ) (h : Polynomial F) :
    pd c I J κ n s h = pd c I (J ∩ Set.Iio p) κ n s h + pd c I (J ∩ Set.Ici p) κ n s h := by
  unfold pd
  rw [B_split c J p n, dir_add_right]

lemma pd_split1 {F : Type} [Field F] [Fintype F] (c : ℝ) (I J : Set ℝ) (p κ : ℝ) (n : ℕ)
    (s : Fˣ) (h : Polynomial F) :
    pd c I J κ n s h = pd c (I ∩ Set.Iio p) J κ n s h + pd c (I ∩ Set.Ici p) J κ n s h := by
  unfold pd
  rw [B_split c I p n, dir_add_left]

lemma pd_empty1 {F : Type} [Field F] [Fintype F] (c : ℝ) (J : Set ℝ) (κ : ℝ) (n : ℕ)
    (s : Fˣ) (h : Polynomial F) : pd c ∅ J κ n s h = 0 := by
  have he := pd_split1 c ∅ J 0 κ n s h
  simp only [Set.empty_inter] at he
  linarith only [he]

lemma pd_empty2 {F : Type} [Field F] [Fintype F] (c : ℝ) (I : Set ℝ) (κ : ℝ) (n : ℕ)
    (s : Fˣ) (h : Polynomial F) : pd c I ∅ κ n s h = 0 := by
  have he := pd_split2 c I ∅ 0 κ n s h
  simp only [Set.empty_inter] at he
  linarith only [he]

lemma pd_adj1 {F : Type} [Field F] [Fintype F] (c : ℝ) (J : Set ℝ) (a b d : ℝ)
    (hab : a ≤ b) (hbd : b ≤ d) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    pd c (Set.Ico a d) J κ n s h = pd c (Set.Ico a b) J κ n s h + pd c (Set.Ico b d) J κ n s h := by
  have h₁ : Set.Ico a d ∩ Set.Iio b = Set.Ico a b := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hx.2.trans_le hbd⟩, hx.2⟩⟩
  have h₂ : Set.Ico a d ∩ Set.Ici b = Set.Ico b d := by
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hab.trans hx.1, hx.2⟩, hx.1⟩⟩
  rw [pd_split1 c (Set.Ico a d) J b, h₁, h₂]

lemma pd_sum {F : Type} [Field F] [Fintype F] (c : ℝ) (J : Set ℝ) (M : ℕ) (x : ℕ → ℝ)
    (h₀ : x 0 = 6/25) (hM : x M = 1/3) (hmono : Monotone x)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    pd c low J κ n s h =
      ∑ i : Fin M, pd c (Set.Ico (x i.val) (x (i.val+1))) J κ n s h := by
  let A := fun i : ℕ => pd c (Set.Ico (x 0) (x i)) J κ n s h
  have step (i : ℕ) : pd c (Set.Ico (x i) (x (i+1))) J κ n s h = A (i+1) - A i := by
    dsimp only [A]
    rw [pd_adj1 c J (x 0) (x i) (x (i+1)) (hmono (Nat.zero_le _))
      (hmono (Nat.le_succ _)), add_sub_cancel_left]
  simp_rw [step]
  rw [Fin.sum_univ_eq_sum_range (fun i => A (i+1) - A i), sum_range_sub]
  dsimp only [A]
  unfold low
  rw [h₀, hM, Set.Ico_self, pd_empty1, sub_zero]

/-- From directional `emp` vanishing to `pd` vanishing. -/
lemma pd_of_emp (F : Type) [Field F] [Fintype F] (c : ℝ) (hc : 0 < c)
    (I J : Set ℝ) (hi : Inside I) (hj : Inside J)
    (hv : Vanish (F := F) (fun κ n s h => emp κ n s h (B c I n) (B c J n))) :
    Vanish (F := F) (pd c I J) := by
  intro ε hε
  obtain ⟨u, hu, H⟩ := hv (ε/2) (half_pos hε)
  obtain ⟨v, hv₀, hlo⟩ := thin_modelD c hc I hi (ε/2) (half_pos hε)
  obtain ⟨w', hw, hhi⟩ := thin_modelD c hc J hj 1 one_pos
  refine ⟨min u (min v w'), lt_min hu (lt_min hv₀ hw), fun κ hκ hk => ?_⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hk
  obtain ⟨h₃, h₄⟩ := le_min_iff.mp h₂
  filter_upwards [H κ hκ h₁, hlo κ hκ h₃, hhi κ hκ h₄] with n hs hl hh
  intro s h hgood
  have he := hs s h hgood
  have hprod : |model κ n (B c I n) * model κ n (B c J n)| ≤ ε / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hl hh (abs_nonneg _) (half_pos hε).le).trans_eq (mul_one _)
  unfold pd dir
  rw [abs_le] at he hprod ⊢
  constructor <;> linarith only [he, hprod]

lemma far₁D (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (I J : Set ℝ) (hi : Inside I) (hj : Inside J)
    (d l e : ℝ) (hd : 0 < d) (hl : 0 ≤ l) (hle : l < e)
    (he : d + 2*e < 1) (h4 : 4*d < 1+l)
    (hI : ∀ t ∈ I, t < d) (hJ : ∀ t ∈ J, l ≤ t ∧ t ≤ e) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (B c I n) (B c J n)) := by
  refine peel_rect F h2 c hc J hj d l e hd hl hle he h4 hJ (B c I) ?_ ?_
  · intro n m
    exact (raw_eightD c hc I hi n m).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · intro n _ m _ hmin
    exact short_zeroD c I hi d hd hI n m hmin

set_option maxHeartbeats 800000 in
lemma far₂D (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (I J : Set ℝ) (hi : Inside I) (hj : Inside J)
    (d l e : ℝ) (hd : 0 < d) (hl : 0 ≤ l) (hle : l < e)
    (he : d + 2*e < 1) (h4 : 4*d < 1+l) (hd4 : 1/4 < d)
    (hI : ∀ t ∈ I, 1-2*d < t) (hJ : ∀ t ∈ J, l ≤ t ∧ t ≤ e) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (B c I n) (B c J n)) := by
  let ψ := testRectD c I
  let f := fun n m => B c I n m - sel ψ (19/40) n m
  have hp : ∀ t, |ψ t| ≤ 1 := testRect_boundD c hc I hi
  have hf : ∀ n m, |f n m| ≤ 6*(8:ℝ)^m.card := by
    intro n m
    unfold f
    refine (abs_sub _ _).trans ?_
    have hu := raw_eightD c hc I hi n m
    have hv : |sel ψ (19/40) n m| ≤ (8:ℝ)^m.card :=
      (sel_bound ψ hp _ n m).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    linarith only [hu, hv, abs_nonneg (B c I n m)]
  have hz := peel_rect F h2 c hc J hj d l e hd hl hle he h4 hJ f hf
    (fun n hn m hm hmin => sub_eq_zero.mpr (long_eqD c I hi d hd hd4 hI n hn m hm hmin))
  have hv := van_add hz (swap_rect F h2 c hc J hj ψ hp)
  have hadd (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
      emp κ n s h (f n) (B c J n) + emp κ n s h (sel ψ (19/40) n) (B c J n) =
        emp κ n s h (B c I n) (B c J n) := by
    unfold emp
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    dsimp only [f]
    rw [ite_add_ite, ← add_mul, sub_add_cancel, zero_add]
  simpa only [hadd] using hv

lemma thinD (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I J : Set ℝ) (a b δ : ℝ), Inside I → Inside J → 0 < δ →
      (∀ t ∈ I, a ≤ t ∧ t ≤ a+δ) → (∀ t ∈ J, b ≤ t ∧ t ≤ b+δ) →
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) h, good n s h →
          |pd c I J κ n s h| ≤ C*δ^2 + ε := by
  obtain ⟨C, hC, H⟩ := cost
  refine ⟨C^2, by positivity, fun I J a b δ hi hj hδ hI hJ ε hε => ?_⟩
  have hi' := H I a δ hi hδ hI
  have hj' := H J b δ hj hδ hJ
  have hR : 0 ≤ C*δ := by positivity
  obtain ⟨u, hu, h₁⟩ := thin_dirD F h2 c hc I J hi hj _ hR hi' hj' ε hε
  refine ⟨u, hu, fun κ hκ hκk => ?_⟩
  filter_upwards [h₁ κ hκ hκk] with n hn₁
  intro s h hh
  have hleft := hn₁ s h hh
  unfold pd
  rw [mul_pow] at hleft
  exact hleft

set_option maxHeartbeats 1300000 in
lemma grid_rowD (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (J : Set ℝ) (hj : Inside J)
    (a b Δ : ℝ) (ha : 6/25 ≤ a) (hb : b ≤ 1/3) (hab : b = a + Δ)
    (hΔ : 0 < Δ) (hsmall : Δ ≤ 1/100) :
    ∃ (P : ℝ → ℕ → Fˣ → Polynomial F → ℝ) (K : Set ℝ) (z : ℝ),
      Inside K ∧ (∀ t ∈ K, z ≤ t ∧ t ≤ z + 5*Δ) ∧
      pd (F := F) c (Set.Ico a b) J =
        (fun κ n s h => P κ n s h + pd c (Set.Ico a b) K κ n s h) ∧ Vanish P := by
  let I := Set.Ico a b
  let p := a - Δ
  let q := if b ≤ 1/3 - Δ then (1-b)/2 - Δ else p
  let r := (1-a)/2 + Δ
  let J₁ := J ∩ Set.Iio p
  let A := J ∩ Set.Ici p
  let J₂ := A ∩ Set.Iio q
  let C := A ∩ Set.Ici q
  let K := C ∩ Set.Iio r
  let J₃ := C ∩ Set.Ici r
  have hi : Inside I := fun t ht =>
    ⟨ha.trans ht.1, ht.2.le.trans (hb.trans (by norm_num))⟩
  have hi₁ : Inside J₁ := fun t ht => hj t ht.1
  have hi₂ : Inside J₂ := fun t ht => hj t ht.1.1
  have hi₃ : Inside J₃ := fun t ht => hj t ht.1.1.1
  have hk : Inside K := fun t ht => hj t ht.1.1.1
  have hab' : a < b := by linarith
  have hI : ∀ t ∈ I, a ≤ t ∧ t ≤ b := fun _ ht => ⟨ht.1, ht.2.le⟩
  have v₁ : Vanish (F := F) (pd c I J₁) := by
    refine pd_of_emp F c hc I J₁ hi hi₁ (van_flip F h2 (B c J₁) (B c I) ?_)
    refine far₁D F h2 c hc J₁ I hi₁ hi (a - Δ/2) a b
      (by linarith) (by linarith) hab' (by linarith) (by linarith) ?_ hI
    intro t ht
    have ht' : t < a - Δ := ht.2
    linarith
  have v₂ : Vanish (F := F) (pd c I J₂) := by
    by_cases he : b ≤ 1/3 - Δ
    · have hq : q = (1-b)/2 - Δ := ite_eq_left he
      refine pd_of_emp F c hc I J₂ hi hi₂ ?_
      refine far₁D F h2 c hc I J₂ hi hi₂ (b + Δ/8) p q
        (by linarith) (by unfold p; linarith) (by unfold p; linarith)
        (by linarith) (by unfold p; linarith) ?_ ?_
      · intro t ht
        exact (hI t ht).2.trans_lt (by linarith)
      · exact fun t ht => ⟨ht.1.2, le_of_lt ht.2⟩
    · have hq : q = p := ite_eq_right he
      have hJ₂ : J₂ = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
        (not_lt.mpr (show p ≤ t from ht.1.2)) (hq ▸ (show t < q from ht.2))
      rw [hJ₂]
      intro ε hε
      refine ⟨1, one_pos, fun _ _ _ => Filter.Eventually.of_forall fun _ _ _ _ => ?_⟩
      rw [pd_empty2, abs_zero]
      exact hε.le
  have v₃ : Vanish (F := F) (pd c I J₃) := by
    refine pd_of_emp F c hc I J₃ hi hi₃ (van_flip F h2 (B c J₃) (B c I) ?_)
    refine far₂D F h2 c hc J₃ I hi₃ hi ((1+a)/4 - Δ/4) a b
      (by linarith) (by linarith) hab' (by linarith) (by linarith) (by linarith) ?_ hI
    intro t ht
    have ht' : (1-a)/2 + Δ ≤ t := ht.2
    linarith
  let P := fun κ n (s : Fˣ) (h : Polynomial F) =>
    pd c I J₁ κ n s h + pd c I J₂ κ n s h + pd c I J₃ κ n s h
  refine ⟨P, K, q, hk, ?_, ?_, van_add (van_add v₁ v₂) v₃⟩
  · intro t ht
    have ht' : t < r := ht.2
    have hr : r ≤ q + 5 * Δ := by
      unfold r q p
      split <;> linarith
    exact ⟨ht.1.2, ht'.le.trans hr⟩
  · funext κ n s h
    change pd c I J κ n s h = _
    rw [pd_split2 c I J p, pd_split2 c I A q, pd_split2 c I C r]
    change pd c I J₁ κ n s h + (pd c I J₂ κ n s h +
        (pd c I K κ n s h + pd c I J₃ κ n s h)) =
      (pd c I J₁ κ n s h + pd c I J₂ κ n s h + pd c I J₃ κ n s h) +
        pd c I K κ n s h
    ring

set_option maxHeartbeats 1000000 in
lemma gridD (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (J : Set ℝ) (hj : Inside J) :
    Vanish (F := F) (pd c low J) := by
  obtain ⟨C, hC, hthin⟩ := thinD F h2 c hc
  apply van_grid C hC
  intro M hM
  let Δ : ℝ := (1/3 - 6/25) / M
  let x := fun j : ℕ => (6/25:ℝ) + j*Δ
  have hM' : (100:ℝ) ≤ M := by exact_mod_cast hM
  have hpos : (0:ℝ) < M := by linarith
  have hΔ : 0 < Δ := div_pos (by norm_num) hpos
  have hsmall : Δ ≤ 1/100 := (div_le_iff₀ hpos).mpr (by linarith)
  have hδ : 5*Δ ≤ 1/(M:ℝ) := by
    unfold Δ
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hpos]
    norm_num
  have hx₀ : x 0 = 6/25 := by simp [x]
  have hxM : x M = 1/3 := by
    unfold x Δ
    field_simp
    ring
  have hmono : Monotone x := by
    intro i j hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hΔ.le)
  have hx (i : ℕ) : x (i+1) = x i + Δ := by
    unfold x
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  have ha (i : Fin M) : 6/25 ≤ x i.val := hx₀.symm.le.trans (hmono (Nat.zero_le i.val))
  have hb (i : Fin M) : x (i.val+1) ≤ 1/3 := (hmono (show i.val+1 ≤ M from i.isLt)).trans_eq hxM
  let I := fun i : Fin M => Set.Ico (x i.val) (x (i.val+1))
  have hi (i : Fin M) : Inside (I i) := fun _ ht =>
    ⟨(ha i).trans ht.1, ht.2.le.trans ((hb i).trans (by norm_num))⟩
  choose P K z hk hz hsplit hv using
    fun i : Fin M => grid_rowD F h2 c hc J hj (x i.val) (x (i.val+1)) Δ
      (ha i) (hb i) (hx i.val) hΔ hsmall
  refine ⟨P, fun i => pd c (I i) (K i), ?_, hv, ?_⟩
  · funext κ n s h
    rw [pd_sum c J M x hx₀ hxM hmono]
    exact sum_congr rfl fun i _ => by rw [hsplit i]
  · intro i ε hε
    have hI : ∀ t ∈ I i, x i.val ≤ t ∧ t ≤ x i.val + 1/(M:ℝ) := by
      intro t ht
      refine ⟨ht.1, ht.2.le.trans ?_⟩
      rw [hx]
      exact add_le_add le_rfl (by linarith)
    have hK : ∀ t ∈ K i, z i ≤ t ∧ t ≤ z i + 1/(M:ℝ) := fun t ht =>
      ⟨(hz i t ht).1, (hz i t ht).2.trans (add_le_add le_rfl hδ)⟩
    have he := hthin (I i) (K i) (x i.val) (z i) (1/(M:ℝ)) (hi i) (hk i)
      (one_div_pos.mpr hpos) hI hK ε hε
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at he
    exact he


end
end SfsGrid

namespace SfsDir
open Hat SubRectSelected Finset EightSecondProof
open scoped Classical
noncomputable section

lemma raw_congrD (I : Set ℝ) (a b : ℝ → ℝ) (n : ℕ)
    (hab : ∀ t ∈ I, a t = b t) : raw I a n = raw I b n := by
  funext m
  unfold raw
  refine sum_congr rfl fun S _ => ?_
  split
  next h => rw [hab _ h]
  · rfl

lemma raw_split (I : Set ℝ) (g : ℝ → ℝ) (p : ℝ) (n : ℕ) :
    raw I g n = fun m => raw (I ∩ Set.Iio p) g n m + raw (I ∩ Set.Ici p) g n m := by
  funext m
  unfold raw
  rw [← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases ht : mass n m U < p
  · simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, ht, not_le.mpr ht,
      and_true, and_false, ↓reduceIte, add_zero]
  · simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ici, ht, le_of_not_gt ht,
      and_true, and_false, ↓reduceIte, zero_add]

lemma model_smallD (I : Set ℝ) (f : ℝ → ℝ)
    (hI : ∀ t ∈ I, 6/25 ≤ t ∧ t ≤ 1/2) (hf : ∀ t ∈ I, |f t| ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, |model κ n (raw I f n)| ≤ ε := by
  have hI' : ∀ t ∈ I, 1/5 ≤ t ∧ t ≤ 21/40 := fun t ht =>
    ⟨le_trans (by norm_num : (1:ℝ)/5 ≤ 6/25) (hI t ht).1, (hI t ht).2.trans (by norm_num)⟩
  obtain ⟨k, hk, H⟩ := OddtwinHalfOddPeelingProof.model_bound_wide I f hI' hf hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn
  have he : raw I f n = OddtwinHalfOddPeelingProof.mark n I f := by
    funext m
    unfold raw OddtwinHalfOddPeelingProof.mark
    refine sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  rw [he]
  exact hn

lemma upper_oneD (n : ℕ) (m : Multiset ℕ)
    (hmin : ∀ j ∈ m, 263 / 1000 ≤ (j : ℝ) / n)
    (S : Finset ↥(mLabels m)) (hpos : 0 < mass n m S) (hlt : mass n m S < 526 / 1000) :
    S.card = 1 := by
  have hbound : (S.card : ℝ) * (263 / 1000) ≤ mass n m S := by
    calc
      _ = ∑ _x ∈ S, (263 / 1000 : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ mass n m S := by
        unfold mass
        refine sum_le_sum fun x _ => ?_
        exact hmin x.1.1 (Multiset.count_pos.mp
          ((Nat.zero_le _).trans_lt ((mem_mLabels m x.1).mp x.2)))
  have htwo : (S.card : ℝ) < 2 := by linarith only [hbound, hlt]
  have htwo' : S.card < 2 := by exact_mod_cast htwo
  have hne : S.card ≠ 0 := by
    intro h
    rw [card_eq_zero.mp h] at hpos
    simp [mass] at hpos
  omega

set_option maxHeartbeats 600000 in
lemma upper_eqD (n : ℕ) (hn : 0 < n) (m : Multiset ℕ) (hm : m.sum = n)
    (hmin : ∀ j ∈ m, 263 / 1000 ≤ (j : ℝ) / n) :
    SubRow.marks SubRow.upper n m = sel (SubRow.selWt SubRow.upper) (1 / 2) n m := by
  unfold SubRow.marks raw sel
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : mass n m S ∈ SubRow.upper
  · have htotal : mass n m Sᶜ + mass n m S = 1 := by
      unfold mass
      rw [sum_compl_add_sum]
      exact DswCubicOT.RoughDiscrepancy.sum_partWeight hn hm
    have hlo : 19 / 40 ≤ mass n m S := hS.1
    have hhi : mass n m S ≤ 1 / 2 := hS.2
    have h₁ := upper_oneD n m hmin S
      (by linarith only [hlo]) (by linarith only [hhi])
    have h₂ := upper_oneD n m hmin Sᶜ
      (by linarith only [htotal, hhi]) (by linarith only [htotal, hlo])
    rw [ite_eq_left hS, ite_eq_left hhi, SubRow.selWt, ite_eq_left hS, h₁, h₂, mul_comm]
  · simp only [SubRow.selWt, ite_eq_right hS, mul_zero, ite_self]

lemma B_eq_raw (c : ℝ) (J : Set ℝ) (hJ : ∀ t ∈ J, 1/3 ≤ t) (n : ℕ) :
    SubCompress.B c J n = raw J (fun _ => 1) n := by
  refine raw_congrD J (SubCompress.w c) (fun _ => 1) n fun t ht => ?_
  rw [SubCompress.w, ite_eq_right (not_lt.mpr (hJ t ht))]

lemma B_eq_rawF (c : ℝ) (J : Set ℝ) (hJ : ∀ t ∈ J, 1/3 ≤ t) :
    SubCompress.B c J = raw J (fun _ => 1) := funext fun n => B_eq_raw c J hJ n

lemma low_weightD (n : ℕ) :
    SubCompress.B (1/3) SubCompress.low n = SubRow.marks SubRow.low n := by
  refine raw_congrD SubCompress.low (SubCompress.w (1/3)) SubRow.center n fun t ht => ?_
  have ht' : t < 1/3 := ht.2
  have hn : t ≠ 1/2 := by linarith only [ht']
  rw [SubCompress.w, ite_eq_left ht', min_eq_right (by norm_num : (1:ℝ)/3 ≤ 1),
    SubRow.center, ite_eq_right hn, one_mul]

lemma split_marksD (a b d : ℝ) (hab : a ≤ b) (hbd : b ≤ d) (n : ℕ) :
    SubRow.marks (Set.Icc a d) n =
      fun m => SubRow.marks (Set.Ico a b) n m + SubRow.marks (Set.Icc b d) n m := by
  funext m
  unfold SubRow.marks raw
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rcases lt_or_ge (mass n m S) b with ht | ht
  · have hnot : mass n m S ∉ Set.Icc b d := fun h => ht.not_ge h.1
    have he : mass n m S ∈ Set.Icc a d ↔ mass n m S ∈ Set.Ico a b :=
      ⟨fun h => ⟨h.1, ht⟩, fun h => ⟨h.1, ht.le.trans hbd⟩⟩
    rw [ite_eq_right hnot, add_zero]
    exact congrArg (fun p : Prop => @ite ℝ p (Classical.propDecidable p)
      (SubRow.center (mass n m S) * (-1:ℝ)^Sᶜ.card) 0) (propext he)
  · have hnot : mass n m S ∉ Set.Ico a b := fun h => ht.not_gt h.2
    have he : mass n m S ∈ Set.Icc a d ↔ mass n m S ∈ Set.Icc b d :=
      ⟨fun h => ⟨ht, h.2⟩, fun h => ⟨hab.trans ht, h.2⟩⟩
    rw [ite_eq_right hnot, zero_add]
    exact congrArg (fun p : Prop => @ite ℝ p (Classical.propDecidable p)
      (SubRow.center (mass n m S) * (-1:ℝ)^Sᶜ.card) 0) (propext he)

-- The directional, general-row free-kernel cancellation: `emp (marks middle) (raw [u,U) 1)` vanishes for `1/3 ≤ u < U < 3/8`.
set_option maxHeartbeats 2000000 in
theorem middleDir (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (u U : ℝ) (hu : 1/3 ≤ u) (hU : U < 3/8) :
    Vanish (F := F) (fun κ n s h =>
      emp κ n s h (SubRow.marks SubRow.middle n) (raw (Set.Ico u U) (fun _ => 1) n)) := by
  set J := Set.Ico u U with hJdef
  have hJ1 : ∀ t ∈ J, 1/3 ≤ t := fun t ht => hu.trans ht.1
  have hin : SubCompress.Inside J := fun t ht =>
    ⟨by linarith only [hJ1 t ht], by linarith only [ht.2, hU]⟩
  -- total
  have hfull : Vanish (F := F) (fun κ n s h =>
      emp κ n s h (SubRow.marks SubRow.total n) (raw J (fun _ => 1) n)) := by
    by_cases hJe : U ≤ 1/3
    · have hJ0 : J = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
        (not_lt.mpr ((hu.trans ht.1))) (ht.2.trans_le hJe)
      have h0 := switchedDir F h2 ∅ (3/8 - 1/100) (fun t ht => absurd ht (Set.notMem_empty t))
        (by norm_num) (by norm_num) SubRow.total (2501/10000) (by norm_num) (by norm_num)
        (by norm_num) (fun _ ht => ht) (fun n hn m hm hmin => SubRow.triple n hn m hm
          fun j hj => lt_of_lt_of_le (by norm_num : (1:ℝ)/4 < 2501/10000) (hmin j hj))
      rw [B_eq_rawF 1 ∅ (fun t ht => absurd ht (Set.notMem_empty t))] at h0
      rw [hJ0]
      exact h0
    · have hJe' : 1/3 < U := lt_of_not_ge hJe
      have h0 := switchedDir F h2 J U (fun t ht => ⟨hJ1 t ht, ht.2.le⟩) hJe'
        (by linarith only [hU]) SubRow.total (5/8 - U) (by linarith only [hU])
        (by linarith only [hJe']) (by linarith only [hU]) (fun _ ht => ht)
        (fun n hn m hm hmin => SubRow.triple n hn m hm
          fun j hj => lt_of_lt_of_le (by linarith only [hU]) (hmin j hj))
      rw [B_eq_rawF 1 J hJ1] at h0
      exact h0
  -- low
  have hlow : Vanish (F := F) (fun κ n s h =>
      emp κ n s h (SubRow.marks SubRow.low n) (raw J (fun _ => 1) n)) := by
    have hg := SfsGrid.gridD F h2 (1/3) (by norm_num) J hin
    intro ε hε
    obtain ⟨k₁, hk₁, H₁⟩ := hg (ε/2) (half_pos hε)
    obtain ⟨k₂, hk₂, H₂⟩ := model_smallD SubRow.low SubRow.center
      (fun t ht => ⟨ht.1, by linarith only [ht.2]⟩)
      (fun t ht => center_bdD t ⟨ht.1, by linarith only [ht.2]⟩) (ε/2) (half_pos hε)
    obtain ⟨k₃, hk₃, H₃⟩ := model_smallD J (fun _ => 1)
      (fun t ht => ⟨by linarith only [hJ1 t ht], by linarith only [ht.2, hU]⟩)
      (fun _ _ => by norm_num) 1 one_pos
    refine ⟨min k₁ (min k₂ k₃), lt_min hk₁ (lt_min hk₂ hk₃), fun κ hκ hkκ => ?_⟩
    obtain ⟨ha, hb⟩ := le_min_iff.mp hkκ
    obtain ⟨hb, hd⟩ := le_min_iff.mp hb
    filter_upwards [H₁ κ hκ ha, H₂ κ hκ hb, H₃ κ hκ hd] with n hn₁ hn₂ hn₃ s h hh
    have h₁ := hn₁ s h hh
    unfold SfsGrid.pd dir at h₁
    rw [low_weightD, B_eq_raw (1/3) J hJ1] at h₁
    have hprod : |model κ n (SubRow.marks SubRow.low n) * model κ n (raw J (fun _ => 1) n)|
        ≤ ε/2 := by
      rw [abs_mul]
      exact (mul_le_mul hn₂ hn₃ (abs_nonneg _) (half_pos hε).le).trans_eq (mul_one _)
    rw [abs_le] at h₁ hprod ⊢
    constructor <;> linarith only [h₁, hprod]
  -- upper, below 46/125
  have hup₁ : Vanish (F := F) (fun κ n s h =>
      emp κ n s h (SubRow.marks SubRow.upper n) (raw (J ∩ Set.Iio (46/125)) (fun _ => 1) n)) := by
    have hJ' : ∀ t ∈ J ∩ Set.Iio (46/125), 1/3 ≤ t ∧ t ≤ 46/125 :=
      fun t ht => ⟨hJ1 t ht.1, (show t < 46/125 from ht.2).le⟩
    have h0 := switchedDir F h2 (J ∩ Set.Iio (46/125)) (46/125) hJ' (by norm_num) (by norm_num)
      SubRow.upper (263/1000) (by norm_num) (by norm_num) (by norm_num)
      (fun t ht => ⟨le_trans (by norm_num : (6:ℝ)/25 ≤ 19/40) ht.1, ht.2⟩) upper_eqD
    rw [B_eq_rawF 1 _ (fun t ht => (hJ' t ht).1)] at h0
    exact h0
  -- upper, from 46/125
  have hup₂ : Vanish (F := F) (fun κ n s h =>
      emp κ n s h (SubRow.marks SubRow.upper n) (raw (J ∩ Set.Ici (46/125)) (fun _ => 1) n)) := by
    refine rectangleDir F h2 (J ∩ Set.Ici (46/125)) SubRow.upper (fun _ => 1) SubRow.center
      ?_ (fun _ hx => hx) (fun _ _ => le_of_eq abs_one) ?_
    · intro x hx
      exact ⟨hx.2, by linarith only [hx.1.2, hU]⟩
    · intro x hx
      exact center_bdD x ⟨le_trans (by norm_num : (6:ℝ)/25 ≤ 19/40) hx.1, hx.2⟩
  have hup : Vanish (F := F) (fun κ n s h =>
      emp κ n s h (SubRow.marks SubRow.upper n) (raw J (fun _ => 1) n)) := by
    have ha := van_add hup₁ hup₂
    intro ε hε
    obtain ⟨k, hk, H⟩ := ha ε hε
    refine ⟨k, hk, fun κ hκ hκk => ?_⟩
    filter_upwards [H κ hκ hκk] with n hn s h hh
    rw [raw_split J (fun _ => 1) (46/125) n, emp_add_right]
    exact hn s h hh
  have hv := van_add hfull (van_mul (-1) (van_add hlow hup))
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn s h hh
  have he := hn s h hh
  have hsplit : SubRow.marks SubRow.total n = fun m => SubRow.marks SubRow.low n m +
      (SubRow.marks SubRow.middle n m + SubRow.marks SubRow.upper n m) := by
    unfold SubRow.total SubRow.low SubRow.middle SubRow.upper
    rw [split_marksD (6/25) (1/3) (1/2) (by norm_num) (by norm_num) n,
      split_marksD (1/3) (19/40) (1/2) (by norm_num) (by norm_num) n]
  rw [hsplit, emp_add_left, emp_add_left] at he
  convert he using 2
  ring

end
end SfsDir

namespace SfsBridge
open scoped BigOperators Classical Polynomial
open Polynomial Finset UniqueFactorizationMonoid
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.ExactIdentities
noncomputable section

theorem sum_fin_eqB {K : Type} [Field K] (n : ℕ) (a : Fin n → K) :
    (∑ i : Fin n, Polynomial.C (a i) * (Polynomial.X : K[X]) ^ i.val) =
      ((Polynomial.degreeLTEquiv K n).symm a).val := by
  simp only [Polynomial.C_mul_X_pow_eq_monomial]
  rfl

theorem mem_MfinB {K : Type} [Field K] [Fintype K] (n : ℕ) (Y : K[X]) :
    Y ∈ (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    ↔ Y ∈ DswCubicOT.M K n := by
  rw [DswCubicOT.mem_M_iff_sub_X_pow_mem_V, Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩
    rw [add_sub_cancel_left, sum_fin_eqB]
    exact ((Polynomial.degreeLTEquiv K n).symm a).property
  · intro hY
    refine ⟨Polynomial.degreeLTEquiv K n ⟨Y - Polynomial.X ^ n, hY⟩, Finset.mem_univ _, ?_⟩
    rw [sum_fin_eqB, LinearEquiv.symm_apply_apply]
    simp

theorem mem_uptoB {K : Type} [Field K] [Fintype K] (y : ℕ) (P : K[X]) :
    P ∈ (Finset.range (y+1)).biUnion (fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val))
    ↔ P.Monic ∧ P.natDegree ≤ y := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hP⟩
    have h1 := (mem_MfinB k P).mp hP
    exact ⟨h1.1, h1.2 ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩
  · rintro ⟨hm, hd⟩
    exact ⟨P.natDegree, Finset.mem_range.mpr (Nat.lt_succ_of_le hd),
      (mem_MfinB _ P).mpr ⟨hm, rfl⟩⟩

theorem rough_iffB {K : Type} [Field K] [Fintype K] (y : ℕ) (X Y : K[X])
    (hXm : X.Monic) (hYm : Y.Monic) :
    (Squarefree (X*Y) ∧ ∀ P ∈ (Finset.range (y+1)).biUnion (fun n : ℕ =>
      (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)),
        Irreducible P → ¬ P ∣ X*Y) ↔
    (Squarefree (X * Y) ∧ (∀ j ∈ Hat.typ X, y < j) ∧ (∀ j ∈ Hat.typ Y, y < j)) := by
  constructor
  · rintro ⟨hsq, hno⟩
    refine ⟨hsq, ?_, ?_⟩
    · intro j hj
      obtain ⟨P, hPm, rfl⟩ := Multiset.mem_map.mp hj
      have hinfo := (Polynomial.mem_normalizedFactors_iff hXm.ne_zero).mp hPm
      by_contra hle
      rw [not_lt] at hle
      exact hno P ((mem_uptoB y P).mpr ⟨hinfo.2.1, hle⟩) hinfo.1
        (hinfo.2.2.trans (dvd_mul_right X Y))
    · intro j hj
      obtain ⟨P, hPm, rfl⟩ := Multiset.mem_map.mp hj
      have hinfo := (Polynomial.mem_normalizedFactors_iff hYm.ne_zero).mp hPm
      by_contra hle
      rw [not_lt] at hle
      exact hno P ((mem_uptoB y P).mpr ⟨hinfo.2.1, hle⟩) hinfo.1
        (hinfo.2.2.trans (dvd_mul_left Y X))
  · rintro ⟨hsq, hx, hy⟩
    refine ⟨hsq, fun P hP hPi hdvd => ?_⟩
    obtain ⟨hPm, hPd⟩ := (mem_uptoB y P).mp hP
    have hPp := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi
    rcases hPp.dvd_or_dvd hdvd with hPX | hPY
    · have hmem : P ∈ normalizedFactors X :=
        (Polynomial.mem_normalizedFactors_iff hXm.ne_zero).mpr ⟨hPi, hPm, hPX⟩
      have hgt := hx P.natDegree (Multiset.mem_map_of_mem _ hmem)
      omega
    · have hmem : P ∈ normalizedFactors Y :=
        (Polynomial.mem_normalizedFactors_iff hYm.ne_zero).mpr ⟨hPi, hPm, hPY⟩
      have hgt := hy P.natDegree (Multiset.mem_map_of_mem _ hmem)
      omega

theorem raw_eq_ZRaw (I : Set ℝ) (w : ℝ → ℝ) (n : ℕ) (m : Multiset ℕ) :
    SubRectSelected.raw I w n m = ZRawType n I w m := rfl

theorem Z_eqB {K : Type} [Field K] [Fintype K] (n : ℕ) (hn : 1 ≤ n) (X : K[X])
    (hXm : X.Monic) (hXd : X.natDegree = n) (hXsq : Squarefree X) (s t : ℝ) (w : ℝ → ℝ) :
    (∑ D ∈ ((Finset.range (n+1)).biUnion (fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val))).filter
        (fun D => D ∣ X ∧ s*n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) < t*n),
      w (D.natDegree / (n:ℝ)) * (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (X/D)).card) =
    SubRectSelected.raw (Set.Ico s t) w n (Hat.typ X) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hX0 : X ≠ 0 := hXm.ne_zero
  have hcond : ∀ D : K[X], (s*n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) < t*n) ↔
      ((D.natDegree : ℝ) / (n : ℝ)) ∈ Set.Ico s t := by
    intro D
    rw [Set.mem_Ico, le_div_iff₀ hnR, div_lt_iff₀ hnR]
  have hset : ((Finset.range (n+1)).biUnion (fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val))).filter
        (fun D => D ∣ X ∧ s*n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) < t*n) =
      (squarefreeMonicDivisors X).filter
        (fun D => ((D.natDegree : ℝ) / (n : ℝ)) ∈ Set.Ico s t) := by
    ext D
    rw [Finset.mem_filter, Finset.mem_filter, mem_uptoB, mem_squarefreeMonicDivisors hXsq,
      ← hcond]
    constructor
    · rintro ⟨⟨hm, -⟩, hd, hc⟩
      exact ⟨⟨hm, hd⟩, hc⟩
    · rintro ⟨⟨hm, hd⟩, hc⟩
      refine ⟨⟨hm, ?_⟩, hd, hc⟩
      have := Polynomial.natDegree_le_of_dvd hd hX0
      rw [hXd] at this
      exact this
  rw [hset, Finset.sum_filter, raw_eq_ZRaw,
    show Hat.typ X = DswCubicOT.AsymmetricRough.factorDegreeType X from rfl,
    Conjectures.Goldbach.DswCubic.ModelDecay.ZRawType_factorDegreeType_eq
      (n := n) hXm hXsq (Set.Ico s t) w]
  exact Finset.sum_congr rfl fun D _ => by congr

theorem marks_middleB (n : ℕ) : SubRow.marks SubRow.middle n =
    SubRectSelected.raw (Set.Ico (1/3) (19/40)) (fun v => v - 1/3) n := by
  unfold SubRow.marks SubRow.middle
  refine SfsDir.raw_congrD _ _ _ n fun t ht => ?_
  have hn : t ≠ 1/2 := by
    have h1 := ht.2
    intro h
    rw [h] at h1
    norm_num at h1
  rw [SubRow.center, if_neg hn, one_mul]

theorem enc_monicB {K : Type} [Field K] (n : ℕ) (x : Fin n → K) :
    (Hat.enc n x).Monic ∧ (Hat.enc n x).natDegree = n := by
  have hlt : (∑ i : Fin n, Polynomial.C (x i) * (Polynomial.X : K[X]) ^ (i:ℕ)).degree <
      (n : WithBot ℕ) := by
    rw [← Polynomial.mem_degreeLT]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Polynomial.mem_degreeLT]
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast i.isLt)
  refine ⟨Polynomial.monic_X_pow_add hlt, ?_⟩
  exact (Polynomial.natDegree_add_eq_left_of_degree_lt
    (by rwa [Polynomial.degree_X_pow])).trans (Polynomial.natDegree_X_pow n)

theorem affine_monicB {K : Type} [Field K] (n : ℕ) (a : K) (h X : K[X])
    (hdeg : (h - Polynomial.C (1-a) * Polynomial.X ^ n).natDegree < n)
    (hXm : X.Monic) (hXd : X.natDegree = n) :
    (Polynomial.C a * X + h).Monic ∧ (Polynomial.C a * X + h).natDegree = n := by
  have hlt1 : (X - Polynomial.X ^ n).degree < (n : WithBot ℕ) := by
    have h1 : (X - Polynomial.X ^ n).degree < X.degree :=
      Polynomial.degree_sub_lt (by rw [Polynomial.degree_eq_natDegree hXm.ne_zero, hXd,
        Polynomial.degree_X_pow])
        hXm.ne_zero (by rw [hXm.leadingCoeff, Polynomial.leadingCoeff_X_pow])
    rwa [Polynomial.degree_eq_natDegree hXm.ne_zero, hXd] at h1
  have hlt2 : (h - Polynomial.C (1-a) * Polynomial.X ^ n).degree < (n : WithBot ℕ) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hdeg)
  have hsum : (Polynomial.C a * (X - Polynomial.X ^ n) +
      (h - Polynomial.C (1-a) * Polynomial.X ^ n)).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ hlt2)
    exact lt_of_le_of_lt (by rw [← Polynomial.smul_eq_C_mul]; exact Polynomial.degree_smul_le _ _)
      hlt1
  have he : Polynomial.C a * X + h = Polynomial.X ^ n + (Polynomial.C a * (X - Polynomial.X ^ n) +
      (h - Polynomial.C (1-a) * Polynomial.X ^ n)) := by
    simp only [map_sub, map_one]
    ring
  rw [he]
  refine ⟨Polynomial.monic_X_pow_add hsum, ?_⟩
  exact (Polynomial.natDegree_add_eq_left_of_degree_lt
    (by rwa [Polynomial.degree_X_pow])).trans (Polynomial.natDegree_X_pow n)

end
end SfsBridge

theorem Conjectures.Goldbach.DswStepSevenFreeStep : (
by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun n : ℕ => (Finset.univ : Finset (Fin n → K)).image
      (fun a => (Polynomial.X : Polynomial K)^n + ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ i.val)
    let upto := fun n : ℕ => (Finset.range (n+1)).biUnion M
    let rough := fun y (X : Polynomial K) => Squarefree X ∧ ∀ P ∈ upto y, Irreducible P → ¬ P ∣ X
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := q ^ P.val.natDegree
      if P.val ∣ h then (1 - 1/x)⁻¹ else 1 - 1/(x-1)^2
    let Z := fun (n : ℕ) (s t : ℝ) (w : ℝ → ℝ) (X : Polynomial K) =>
      ∑ D ∈ (upto n).filter (fun D => D ∣ X ∧ s*n ≤ (D.natDegree : ℝ) ∧ (D.natDegree : ℝ) < t*n),
        w (D.natDegree / (n:ℝ)) * (-1 : ℝ) ^ (UniqueFactorizationMonoid.normalizedFactors (X/D)).card
    ringChar K = 7 → ∀ u U : ℝ, 1/3 ≤ u → u < U → U < 3/8 →
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1-a) * Polynomial.X ^ n).natDegree < n →
      let D := fun (f g : Polynomial K → ℝ) => ((n:ℝ)^2 / (q^n * S h)) *
        ∑ X ∈ M n, let Y := Polynomial.C a * X + h
                   if rough ⌊κ*n⌋₊ (X*Y) then f X * g Y else 0
      |D (Z n u U (fun _ => 1)) (Z n (1/3) (19/40) (fun v => v-1/3))| ≤ ε
) := by
  classical
  intro K _ _ q M upto rough S Z hchar u U hu huU hU ε hε
  have h2 : (2:K) ≠ 0 := by
    intro h0
    have hc : ((2:ℕ):K) = 0 := by exact_mod_cast h0
    have hd : ringChar K ∣ 2 := (ringChar.spec K 2).mp hc
    rw [hchar] at hd
    norm_num at hd
  have hv := Hat.van_flip K h2 (SubRow.marks SubRow.middle)
    (SubRectSelected.raw (Set.Ico u U) (fun _ => 1)) (SfsDir.middleDir K h2 u U hu hU)
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨min k (1/2), lt_min hk (by norm_num), fun κ hκ hκk => ?_⟩
  have hκk' : κ ≤ k := (lt_of_lt_of_le hκk (min_le_left _ _)).le
  have hκ1 : κ < 1 := by linarith [min_le_right k (1/2)]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (H κ hκ hκk')
  refine ⟨max N₀ 1, fun n hn a ha h hh0 hdeg => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hsl : ((Units.mk0 a ha : Kˣ) : K) = a := Units.val_mk0 ha
  have hgood : Hat.good n (Units.mk0 a ha) h := by
    refine ⟨hh0, ?_⟩
    rw [hsl, Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hdeg)
  have hb := hN₀ n hn0 (Units.mk0 a ha) h hgood
  have hS : S h = Hat.sing h := by
    simp only [S, q, Hat.sing]
    refine tprod_congr fun π => ?_
    simp only [one_div, inv_pow]
  have hsum : ∀ G : Polynomial K → ℝ, (∑ X ∈ M n, G X) = ∑ x : Fin n → K, G (Hat.enc n x) :=
    fun G => Finset.sum_image (fun x _ y _ hxy => OddtwinTerminalStripProof.enc_inj n hxy)
  have hy : Hat.y κ n = ⌊κ * n⌋₊ := by
    unfold Hat.y
    apply min_eq_left
    have hlt : ⌊κ * (n:ℝ)⌋₊ < n := by
      rw [Nat.floor_lt (by positivity)]
      have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
    omega
  have hpt : ∀ x : Fin n → K,
      (if rough ⌊κ*n⌋₊ (Hat.enc n x * (Polynomial.C a * Hat.enc n x + h)) then
        Z n u U (fun _ => 1) (Hat.enc n x) *
          Z n (1/3) (19/40) (fun v => v-1/3) (Polynomial.C a * Hat.enc n x + h) else 0) =
      (if (Polynomial.C ((Units.mk0 a ha : Kˣ) : K) * Hat.enc n x + h).Monic ∧
          (Polynomial.C ((Units.mk0 a ha : Kˣ) : K) * Hat.enc n x + h).natDegree = n ∧
          Squarefree (Hat.enc n x * (Polynomial.C ((Units.mk0 a ha : Kˣ) : K) * Hat.enc n x + h)) ∧
          (∀ j ∈ Hat.typ (Hat.enc n x), Hat.y κ n < j) ∧
          (∀ j ∈ Hat.typ (Polynomial.C ((Units.mk0 a ha : Kˣ) : K) * Hat.enc n x + h), Hat.y κ n < j)
        then SubRectSelected.raw (Set.Ico u U) (fun _ => 1) n (Hat.typ (Hat.enc n x)) *
          SubRow.marks SubRow.middle n
            (Hat.typ (Polynomial.C ((Units.mk0 a ha : Kˣ) : K) * Hat.enc n x + h)) else 0) := by
    intro x
    obtain ⟨hXm, hXd⟩ := SfsBridge.enc_monicB n x
    obtain ⟨hYm, hYd⟩ := SfsBridge.affine_monicB n a h (Hat.enc n x) hdeg hXm hXd
    rw [hsl, hy]
    have hiff := SfsBridge.rough_iffB ⌊κ*n⌋₊ (Hat.enc n x) (Polynomial.C a * Hat.enc n x + h) hXm hYm
    by_cases hr : rough ⌊κ*n⌋₊ (Hat.enc n x * (Polynomial.C a * Hat.enc n x + h))
    · have hr' := hiff.mp hr
      rw [if_pos hr, if_pos ⟨hYm, hYd, hr'⟩]
      have hXsq : Squarefree (Hat.enc n x) := hr'.1.squarefree_of_dvd (dvd_mul_right _ _)
      have hYsq : Squarefree (Polynomial.C a * Hat.enc n x + h) :=
        hr'.1.squarefree_of_dvd (dvd_mul_left _ _)
      have e1 : Z n u U (fun _ => 1) (Hat.enc n x) =
          SubRectSelected.raw (Set.Ico u U) (fun _ => 1) n (Hat.typ (Hat.enc n x)) :=
        SfsBridge.Z_eqB n hn1 _ hXm hXd hXsq u U (fun _ => 1)
      have e2 : Z n (1/3) (19/40) (fun v => v-1/3) (Polynomial.C a * Hat.enc n x + h) =
          SubRow.marks SubRow.middle n (Hat.typ (Polynomial.C a * Hat.enc n x + h)) := by
        refine (SfsBridge.Z_eqB n hn1 _ hYm hYd hYsq (1/3) (19/40) (fun v => v-1/3)).trans ?_
        rw [SfsBridge.marks_middleB]
      rw [e1, e2]
    · rw [if_neg hr, if_neg (fun hc => hr (hiff.mpr hc.2.2))]
  intro D
  have heq : D (Z n u U (fun _ => 1)) (Z n (1/3) (19/40) (fun v => v-1/3)) =
      Hat.emp κ n (Units.mk0 a ha) h (SubRectSelected.raw (Set.Ico u U) (fun _ => 1) n)
        (SubRow.marks SubRow.middle n) := by
    simp only [D]
    unfold Hat.emp
    rw [hS, hsum]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => hpt x)
  rw [heq]
  exact hb
