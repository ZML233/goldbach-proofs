import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.RowDefs
import Conjectures.TwinPrimes.OddtwinHalfTerminalStrip.Emp
import Conjectures.TwinPrimes.OddtwinHalfTerminalStrip.Swap

namespace SubRow
open Hat SubRectSelected
open OddTwin Conjectures.Goldbach.DswProp26Bridge OddtwinTerminalStripProof

-- The two sides of the terminal rectangle may carry different bounded weights.
set_option maxHeartbeats 4000000 in
private lemma rectangle (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I J : Set ℝ) (u w : ℝ → ℝ)
    (hI : ∀ x ∈ I, 46/125 ≤ x ∧ x ≤ 1/2)
    (hJ : ∀ x ∈ J, 19/40 ≤ x ∧ x ≤ 1/2)
    (hwI : ∀ x ∈ I, |u x| ≤ 1) (hwJ : ∀ x ∈ J, |w x| ≤ 1) :
    Hat.Vanish (F := F) (fun κ n s h =>
      Hat.D κ n s h (SubRectSelected.raw I u n) (SubRectSelected.raw J w n)) := by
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
  have hraw₂ : |raw s h g f| ≤ R h := by
    have hswap : raw s h g f =
        raw ((↑s : F)⁻¹) (-Polynomial.C (↑s : F)⁻¹ * h) f g :=
      dsw_swap (y := y₀) s.ne_zero hh_V (fun P => g (Hat.typ P)) (fun P => f (Hat.typ P))
    rw [hswap]
    have hinv : (↑(s⁻¹) : F) = (s : F)⁻¹ := by simp
    have hmem : -Polynomial.C (↑s : F)⁻¹ * h -
        Polynomial.C (1 - (↑(s⁻¹) : F)) * Polynomial.X ^ n ∈ dswV F n := by
      rw [hinv]
      exact dsw_swap_mem s.ne_zero hh_V
    have hrev := hraw s⁻¹ (-Polynomial.C (↑s : F)⁻¹ * h) (dsw_swap_ne s.ne_zero hh_ne) hmem
    rw [hinv] at hrev
    unfold R at hrev
    rw [dsw_swap_density s.ne_zero h] at hrev
    exact hrev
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
  have he₂ := scale g f hraw₂
  change |(Hat.emp κ n s h g f - Hat.model κ n g * Hat.model κ n f +
    (Hat.emp κ n s h f g - Hat.model κ n f * Hat.model κ n g)) / 2| ≤ ε
  rw [mul_comm (Hat.model κ n g)]
  rcases abs_le.mp he₁ with ⟨he₁a, he₁b⟩
  rcases abs_le.mp he₂ with ⟨he₂a, he₂b⟩
  rcases abs_le.mp hmod with ⟨hma, hmb⟩
  exact abs_le.mpr (by constructor <;> linarith only [he₁a, he₁b, he₂a, he₂b, hma, hmb])

lemma reflection (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (i : ℕ) (hi : 2650 ≤ i) (hi' : i ≤ 2698) :
    Hat.Vanish (F := F) (row i upper) := by
  refine rectangle F h2 (Hat.box i) upper (fun _ => 1) center ?_ ?_ ?_ ?_
  · intro x hx
    have hmin : (2650:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi
    have hmax : (i:ℝ) ≤ 2698 := by exact_mod_cast hi'
    constructor <;> linarith only [hx.1, hx.2, hmin, hmax]
  · exact fun _ hx => hx
  · intro _ _
    exact le_of_eq abs_one
  · intro x hx
    unfold center
    split <;> exact abs_le.mpr (by constructor <;> linarith only [hx.1, hx.2])

end SubRow
