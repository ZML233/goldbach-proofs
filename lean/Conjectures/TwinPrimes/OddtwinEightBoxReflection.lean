import Conjectures.TwinPrimes.OddtwinEightBoxReflection.Emp
import Conjectures.TwinPrimes.OddtwinHalfTerminalStrip.Swap
import Conjectures.TwinPrimes.OddtwinHalfTerminalStrip.Linear

open OddTwin Conjectures.Goldbach.DswProp26Bridge
namespace OddtwinTerminalStripProof

set_option maxHeartbeats 4000000 in
lemma scaledBoundEight (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I J : Set ℝ) (hI : ∀ x ∈ I, 455/1000 ≤ x ∧ x ≤ 1/2)
    (hJ : ∀ x ∈ J, 455/1000 ≤ x ∧ x ≤ 1/2) (c : ℝ) (hc : 0 < c) : (by
  classical
  exact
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
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    vanish (fun κ n s h => D κ n s h (Z n I (fun t => (t-c)/(1+c)))
      (Z n J (fun t => (t-c)/(1+c))))) := by
  classical
  intro q sing enc good labels wt Z Zc y typ emp vanish model dir D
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
  let w := fun x : ℝ => (if x = 1/2 then (1:ℝ)/2 else 1) * ((x-c)/(1+c))
  have hJ' (x : ℝ) (hx : x ∈ J) : 46/125 ≤ x ∧ x ≤ 1/2 :=
    ⟨le_trans (by norm_num) (hJ x hx).1, (hJ x hx).2⟩
  have hw (x : ℝ) (hx : 46/125 ≤ x ∧ x ≤ 1/2) : |w x| ≤ 1 := by
    have hdiv : |(x-c)/(1+c)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 1+c), div_le_iff₀ (by positivity), one_mul]
      exact abs_le.mpr (by constructor <;> linarith only [hx.1, hx.2, hc])
    unfold w
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) _).trans hdiv
    split <;> norm_num
  have hwI (x : ℝ) (hx : x ∈ I) := hw x ⟨le_trans (by norm_num) (hI x hx).1, (hI x hx).2⟩
  have hwJ (x : ℝ) (hx : x ∈ J) := hw x (hJ' x hx)
  obtain ⟨k₁, hk₁, mod₁⟩ := model_bound J w hJ' hwJ
    (ε := Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨k₂, hk₂, mod₂⟩ := model_bound I w (fun x hx => ⟨le_trans (by norm_num) (hI x hx).1, (hI x hx).2⟩) hwI
    (ε := Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨k_e, hk_e, hemp_ev⟩ := emp_bound_eight F p hp3 J I w w hJ hI hwJ hwI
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
  have hy_eq : y κ n = ⌊κ * (n : ℝ)⌋₊ := by
    dsimp only [y]
    apply min_eq_left
    have h1 : (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
    have h2 : κ * (n : ℝ) ≤ (n : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      nlinarith
    exact_mod_cast (show (⌊κ * (n : ℝ)⌋₊ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith)
  -- Identify `sing h` with `singularSeries F h`.
  have hsing_eq : sing h = singularSeries F h := by
    unfold sing singularSeries
    refine tprod_congr fun π => ?_
    dsimp only [singularLocalFactor, polyNorm, q]
    rw [if_neg π.property.1.ne_zero, Nat.cast_pow]
  have hsing_pos : 0 < sing h := hsing_eq ▸ singularSeries_pos F hq2 hh_ne
  have hZ (B : Set ℝ) : Z n B (fun t => (t-c)/(1+c)) = mark n B w := by
    funext m
    dsimp only [Z, wt, labels, mark, mLabels, w]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hm : (∑ a ∈ S, (a.1.1 : ℝ) / n) ∈ B
    · simp only [hm, ↓reduceIte]
      by_cases ht : (∑ a ∈ S, (a.1.1 : ℝ) / n) = 1 / 2 <;> (simp only [ht, ↓reduceIte]; rfl)
    · simp only [hm, ↓reduceIte]
  change |D κ n s h (Z n I (fun t => (t-c)/(1+c))) (Z n J (fun t => (t-c)/(1+c)))| ≤ ε
  rw [hZ I, hZ J]
  let f := mark n J w
  let g := mark n I w
  have hmod₁ : |model κ n f| ≤ Real.sqrt (ε / 2) := hm₁
  have hmod₂ : |model κ n g| ≤ Real.sqrt (ε / 2) := hm₂
  have hmod : |model κ n f * model κ n g| ≤ ε / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hmod₁ hmod₂ (abs_nonneg _) (by positivity)).trans_eq
      (by rw [← sq, Real.sq_sqrt (by positivity)])
  let y₀ := ⌊κ * (n : ℝ)⌋₊
  let raw := fun (s₀ : F) (h₀ : Polynomial F) (u v : Multiset ℕ → ℝ) =>
    ∑ P ∈ dswM F n,
      let G := Polynomial.C s₀ * P + h₀
      if dswRough F y₀ (P * G) then u (typ P) * v (typ G) else 0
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
      dsw_swap (y := y₀) s.ne_zero hh_V (fun P => g (typ P)) (fun P => f (typ P))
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
      |emp κ n s h u v| ≤ ε / 2 := by
    have hemp_sum_eq :
        (∑ x : Fin n → F,
          let X := enc n x
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
          then u (typ X) * v (typ Y) else 0) = raw s h u v := by
      unfold raw y₀
      refine Finset.sum_bij (fun x _ => enc n x)
        (fun x _ => Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun _ _ _ _ heq => enc_inj n heq)
        (fun Fp hFp => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hFp
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
          exact ⟨x, Finset.mem_univ _, rfl⟩)
        (fun x _ => ?_)
      have hXm : enc n x ∈ OddTwin.M F n :=
        mem_dswM_iff.mp (Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, rfl⟩)
      have hYm : Polynomial.C (s : F) * enc n x + h ∈ OddTwin.M F n := affine_mem_M hh_V hXm
      have hcond :
          ((Polynomial.C (s : F) * enc n x + h).Monic ∧
            (Polynomial.C (s : F) * enc n x + h).natDegree = n ∧
            Squarefree (enc n x * (Polynomial.C (s : F) * enc n x + h)) ∧
            (∀ j ∈ typ (enc n x), y κ n < j) ∧
            (∀ j ∈ typ (Polynomial.C (s : F) * enc n x + h), y κ n < j)) ↔
          dswRough F ⌊κ * (n : ℝ)⌋₊ (enc n x * (Polynomial.C (s : F) * enc n x + h)) := by
        rw [hy_eq]
        constructor
        · intro hc; exact (rough_iff_typ hXm.1 hYm.1).mp hc.2.2
        · intro hr; exact ⟨hYm.1, hYm.2, (rough_iff_typ hXm.1 hYm.1).mpr hr⟩
      by_cases hr : dswRough F ⌊κ * (n : ℝ)⌋₊ (enc n x * (Polynomial.C (s : F) * enc n x + h))
      · rw [if_pos (hcond.mpr hr), if_pos hr]
      · rw [if_neg (fun hc => hr (hcond.mp hc)), if_neg hr]
    have hemp_abs := hraw'
    rw [← hemp_sum_eq] at hemp_abs
    dsimp only [emp]
    have hq_pos : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
    have hscale_pos : 0 < (n : ℝ) ^ 2 / (q ^ n * sing h) := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    rw [abs_mul, abs_of_pos hscale_pos]
    have hdens := density_mul_y_succ_sq_le hq3_nat ⌊κ * (n : ℝ)⌋₊ hh_ne
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    calc
      (n : ℝ) ^ 2 / (q ^ n * sing h) *
          |∑ x : Fin n → F, _|
        ≤ (n : ℝ) ^ 2 / (q ^ n * sing h) *
            ((ε / 2) * singularSeries F 1 * q ^ n * ((⌊κ * (n : ℝ)⌋₊ : ℝ) + 1) ^ 2 *
              dswDensity F ⌊κ * (n : ℝ)⌋₊ h / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hemp_abs hscale_pos.le
      _ = ((ε / 2) * singularSeries F 1 / sing h) *
            (((⌊κ * (n : ℝ)⌋₊ : ℝ) + 1) ^ 2 * dswDensity F ⌊κ * (n : ℝ)⌋₊ h) := by
          field_simp [hn_ne, (pow_pos hq_pos n).ne', hsing_pos.ne']
      _ ≤ ((ε / 2) * singularSeries F 1 / sing h) *
            ((singularSeries F 1)⁻¹ * singularSeries F h) :=
          mul_le_mul_of_nonneg_left hdens (by positivity)
      _ = ε / 2 := by
          rw [← hsing_eq]
          field_simp [hs1_pos.ne', hsing_pos.ne']
  have he₁ := scale f g hraw₁
  have he₂ := scale g f hraw₂
  change |(emp κ n s h g f - model κ n g * model κ n f +
    (emp κ n s h f g - model κ n f * model κ n g)) / 2| ≤ ε
  rw [mul_comm (model κ n g)]
  rcases abs_le.mp he₁ with ⟨he₁a, he₁b⟩
  rcases abs_le.mp he₂ with ⟨he₂a, he₂b⟩
  rcases abs_le.mp hmod with ⟨hma, hmb⟩
  exact abs_le.mpr (by constructor <;> linarith only [he₁a, he₁b, he₂a, he₂b, hma, hmb])

end OddtwinTerminalStripProof

open OddtwinTerminalStripProof
set_option maxHeartbeats 4000000 in
theorem Conjectures.TwinPrimes.OddtwinEightBoxReflection : (by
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
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let refl := 17 ≤ 50*l ∧ 0 < 2*a+3*l-2 ∧ 0 < 4*a+3*l-3 ∧ 0 < 9*a+2*l-5 ∧ 0 < 1-3*b+2*l
    refl →
    vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Ico a b)) (Zc n c (Set.Ico l e)))) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z Zc y typ emp vanish model dir D knots i j hi hj a b l e c refl hr
  have hpair : i = 3 ∧ j = 3 := by
    dsimp only [refl, a, b, l, e, knots] at hr
    interval_cases i <;> interval_cases j <;> norm_num at hr <;> norm_num
  obtain ⟨rfl, rfl⟩ := hpair
  have hc : 0 < c := by norm_num [c]
  have hI : ∀ x ∈ Set.Ico a b, 455/1000 ≤ x ∧ x ≤ 1/2 := by
    intro x hx
    exact ⟨hx.1, le_trans hx.2.le (by norm_num [b, knots])⟩
  exact unscale F (Set.Ico a b) (Set.Ico l e) c hc
    (scaledBoundEight F h2 (Set.Ico a b) (Set.Ico l e) hI hI c hc)
