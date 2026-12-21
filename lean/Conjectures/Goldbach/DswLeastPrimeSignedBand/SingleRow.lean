import Mathlib
import Conjectures.Goldbach.DswCartierPelletOddRows.ScaleClosure
import Conjectures.Goldbach.DswLeastPrimeSignedBand.Setup

section

open OddCarrier Polynomial Finset Filter
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswLeastPrime

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound

def originA (a : 𝓚) (h E D : Poly) (e₁ e₂ : ℕ) : Finset (Poly × Poly) :=
  (monics e₁ ×ˢ monics e₂).filter fun p => D * p.2 = C a * E * p.1 + h

def activeA (y n v u' : ℕ) (a : 𝓚) (h : Poly) : Finset (Poly × Poly) :=
  (Slice.outer v h ×ˢ Slice.marks y u' h).filter fun r =>
    (originA a h r.1 r.2 (n - v) (n - u')).Nonempty

theorem coprime_of_originA {v : ℕ} {a : 𝓚} {h E D A₀ C₀ : Poly}
    (hE : E ∈ Slice.outer v h) (heq : D * C₀ = C a * E * A₀ + h) :
    IsCoprime E D := by
  have hEi : Irreducible E := (mem_primes.mp (mem_filter.mp hE).1).2.1
  have hEcop : IsCoprime E h := (mem_filter.mp hE).2
  apply hEi.coprime_iff_not_dvd.mpr
  intro hED
  have hEh : E ∣ h := by
    have hh : h = D * C₀ - C a * E * A₀ := by linear_combination -heq
    rw [hh]
    exact dvd_sub (dvd_mul_of_dvd_left hED C₀) (dvd_mul_of_dvd_left (dvd_mul_left E (C a)) A₀)
  exact hEi.not_isUnit (hEcop.isUnit_of_dvd' (dvd_refl E) hEh)

theorem originA_bij {n v u' : ℕ} {a : 𝓚} {h E D A₀ C₀ : Poly}
    (ha : a ≠ 0) (huv : u' + v ≤ n)
    (hE : monicAt v E) (hD : monicAt u' D) (hcop : IsCoprime E D)
    (h0 : (A₀, C₀) ∈ originA a h E D (n - v) (n - u')) (g : Poly → Poly → ℝ) :
    ∑ p ∈ originA a h E D (n - v) (n - u'), g p.1 p.2 =
      ∑ x ∈ vectors (n - u' - v), g (A₀ + D * x) (C₀ + C a * E * x) := by
  set m := n - u' - v
  obtain ⟨h0m, heq0⟩ := mem_filter.mp h0
  obtain ⟨hA0, hC0⟩ := mem_product.mp h0m
  rw [mem_monics] at hA0 hC0
  symm
  refine sum_bij (fun x _ => (A₀ + D * x, C₀ + C a * E * x)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_monics.mpr ?_, mem_monics.mpr ?_⟩, ?_⟩
    · have h1 := (vector_mul hD.1.ne_zero).mpr hx
      rw [hD.2] at h1
      exact monicAt_add hA0 (mem_vectors.mp (vector_raise h1 (by omega)))
    · have h1 := (vector_mul hE.1.ne_zero).mpr (scale_mem_vectors a hx)
      rw [hE.2] at h1
      have heq_mul : C a * E * x = E * (C a * x) := by ring
      rw [heq_mul]
      exact monicAt_add hC0 (mem_vectors.mp (vector_raise h1 (by omega)))
    · linear_combination heq0
  · intro x₁ _ x₂ _ he
    have h1 := (Prod.mk.inj he).1
    exact mul_left_cancel₀ hD.1.ne_zero (add_left_cancel h1)
  · rintro ⟨X, Y⟩ hXY
    obtain ⟨hXYm, heqXY⟩ := mem_filter.mp hXY
    obtain ⟨hXm, hYm⟩ := mem_product.mp hXYm
    rw [mem_monics] at hXm hYm
    have hdiff : D * (Y - C₀) = C a * E * (X - A₀) := by linear_combination heqXY - heq0
    have hcop_ca : IsCoprime D (C a) := ⟨0, C a⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ ha, C_1]⟩
    have hcop_D : IsCoprime D (C a * E) := hcop_ca.mul_right hcop.symm
    obtain ⟨x, hx⟩ : D ∣ X - A₀ := hcop_D.dvd_of_dvd_mul_left ⟨Y - C₀, hdiff.symm⟩
    have hx_mem : x ∈ vectors m := by
      have hd := diff_degree hXm hA0
      rw [hx, show n - v = D.natDegree + m by rw [hD.2]; omega] at hd
      exact (vector_mul hD.1.ne_zero).mp (mem_vectors.mpr hd)
    have hY_eq : Y = C₀ + C a * E * x := by
      have hmul : D * (Y - C₀) = D * (C a * E * x) := by
        rw [hdiff, hx]
        ring
      have hsub := mul_left_cancel₀ hD.1.ne_zero hmul
      linear_combination hsub
    refine ⟨x, hx_mem, Prod.ext ?_ hY_eq.symm⟩
    linear_combination -hx

theorem relaxedCell_eq_activeA {d : ℝ} {y n v u' : ℕ} {a : 𝓚} {h : Poly}
    (ha : a ≠ 0) (hv : y < v) (huv : u' + v ≤ n) (f : Multiset ℕ → ℝ)
    (A₀ C₀ : Poly × Poly → Poly)
    (hAC : ∀ r ∈ activeA y n v u' a h, (A₀ r, C₀ r) ∈ originA a h r.1 r.2 (n - v) (n - u')) :
    relaxedCell d y n a h f v u' =
      ∑ r ∈ activeA y n v u' a h,
        ∑ x ∈ vectors (n - u' - v),
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C a * r.1 * x
          if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
          then shareW d n f v A * OddGoldbach.μ C_val else 0 := by
  unfold relaxedCell
  have h1 :
      (∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
        ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
          if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
          then shareW d n f v X * OddGoldbach.μ Y else 0) =
      ∑ r ∈ Slice.outer v h ×ˢ Slice.marks y u' h,
        ∑ p ∈ originA a h r.1 r.2 (n - v) (n - u'),
          if OddGoldbach.rough y (r.1 * p.1) ∧ OddGoldbach.rough y (r.2 * p.2)
          then shareW d n f v p.1 * OddGoldbach.μ p.2 else 0 := by
    rw [sum_product]
    refine sum_congr rfl fun E _ => sum_congr rfl fun D _ => ?_
    rw [originA, sum_filter, sum_product]
    refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
    by_cases he : D * Y = C a * E * X + h
    · have he' : C a * (E * X) + h = D * Y := by linear_combination -he
      simp [he, he']
    · have he' : ¬ C a * (E * X) + h = D * Y := fun h0 => he (by linear_combination -h0)
      simp [he, he']
  rw [h1, activeA, sum_filter]
  refine sum_congr rfl fun r hr => ?_
  by_cases hne : (originA a h r.1 r.2 (n - v) (n - u')).Nonempty
  · rw [ite_eq_left hne]
    have hr_act : r ∈ activeA y n v u' a h := mem_filter.mpr ⟨hr, hne⟩
    obtain ⟨hE, hD⟩ := mem_product.mp hr
    have h0 := hAC r hr_act
    have hcop := coprime_of_originA hE (mem_filter.mp h0).2
    have hrE : OddGoldbach.rough y r.1 := Pick.prime_rough (mem_filter.mp hE).1 hv
    have hrD : OddGoldbach.rough y r.2 := Slice.marks_rough hD
    rw [originA_bij (g := fun X Y =>
      if OddGoldbach.rough y (r.1 * X) ∧ OddGoldbach.rough y (r.2 * Y)
      then shareW d n f v X * OddGoldbach.μ Y else 0)
      ha huv (Slice.outer_monic hE) (Slice.marks_monic hD) hcop h0]
    refine sum_congr rfl fun x _ => ?_
    rw [rough_unit_factor hrE, rough_unit_factor hrD]
  · rw [ite_eq_right hne, not_nonempty_iff_eq_empty.mp hne, sum_empty]

theorem realRow_eq_inner_sum {n u v m y : ℕ} {a : 𝓚} (ha : a ≠ 0)
    {h E J A₀ C₀ : Poly} (hE : monicAt v E)
    (hrE : OddGoldbach.rough y E) (hrJ : OddGoldbach.rough y J)
    (hC₀ : monicAt (n - u) C₀) (hvm : v + m ≤ n - u)
    (heq : J * C₀ = C a * E * A₀ + h)
    (b : Poly → ℝ) :
    |∑ x ∈ vectors m,
      let A := A₀ + J * x
      let C_val := C₀ + C a * E * x
      if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
      then b A * OddGoldbach.μ C_val else 0| =
    realRow E J h (C (-a) * A₀) C₀ m y (fun X => (b (C (-a⁻¹) * X) : ℂ)) 0 := by
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
  unfold realRow correlation
  refine congrArg norm ?_
  refine sum_bij (fun x _ => C (-a) * x)
    (fun x hx => scale_mem_vectors (-a) hx)
    (fun x₁ _ x₂ _ he => mul_left_cancel₀ (C_ne_zero.mpr hna) he)
    (fun x' hx' => ⟨C (-a⁻¹) * x', scale_mem_vectors (-a⁻¹) hx', by
      rw [← mul_assoc, ← C_mul, neg_mul_neg, mul_inv_cancel₀ ha, C_1, one_mul]⟩)
    (fun x _ => ?_)
  dsimp only
  have hphase : phase 0 (C (-a) * x) = 1 := phase_one _ _ rfl
  rw [hphase, mul_one]
  let A := A₀ + J * x
  let C_val := C₀ + C a * E * x
  have hC_eq : C₀ - E * (C (-a) * x) = C_val := by
    dsimp only [C_val]
    rw [C_neg]
    ring
  have hX_eq : C (-a⁻¹) * (C (-a) * A₀ + J * (C (-a) * x)) = A := by
    have hfactor : C (-a) * A₀ + J * (C (-a) * x) = C (-a) * A := by dsimp only [A]; ring
    rw [hfactor, ← mul_assoc, ← C_mul, neg_mul_neg, inv_mul_cancel₀ ha, C_1, one_mul]
  have hY_eq : E * (C (-a) * A₀) + E * J * (C (-a) * x) = C (-a) * (E * A) := by
    dsimp only [A]
    ring
  have hF_sub : h - (E * (C (-a) * A₀) + E * J * (C (-a) * x)) = J * C_val := by
    dsimp only [A, C_val]
    rw [C_neg]
    linear_combination -heq
  have hpass : (Trunc.pass y h (E * (C (-a) * A₀) + E * J * (C (-a) * x)) : ℂ) =
      if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val then 1 else 0 := by
    unfold Trunc.pass
    rw [hF_sub, hY_eq, rough_C_mul hna, rough_unit_factor hrE, rough_unit_factor hrJ]
    split_ifs <;> simp
  have hsign : Pick.rowSign E J (C (-a) * A₀) C₀ (fun X => (b (C (-a⁻¹) * X) : ℂ)) (C (-a) * x) =
      (b A : ℂ) * (OddGoldbach.μ C_val : ℂ) := by
    unfold Pick.rowSign
    dsimp only
    rw [hX_eq, hC_eq]
  rw [hpass, hsign]
  by_cases hr : OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
  · rw [ite_eq_left hr, ite_eq_left hr]; simp; rfl
  · rw [ite_eq_right hr, ite_eq_right hr]; simp

theorem near_inner_bound {m y : ℕ} {a : 𝓚} (ha : a ≠ 0)
    {h E J A₀ C₀ : Poly} (hy : 1 ≤ y) (hm : 3 + 8 * y ≤ m)
    (hrE : OddGoldbach.rough y E) (hrJ : OddGoldbach.rough y J)
    (heq : J * C₀ = C a * E * A₀ + h)
    {b : Poly → ℝ} (hb : ∀ X, |b X| ≤ 1) :
    |∑ x ∈ vectors m,
      let A := A₀ + J * x
      let C_val := C₀ + C a * E * x
      if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
      then b A * OddGoldbach.μ C_val else 0| ≤
      (𝓺 : ℝ) ^ m * OddGoldbach.avoid y h * (1 + rate 2 0) := by
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hpt : ∀ x ∈ vectors m,
      |if OddGoldbach.rough y (A₀ + J * x) ∧ OddGoldbach.rough y (C₀ + C a * E * x)
       then b (A₀ + J * x) * OddGoldbach.μ (C₀ + C a * E * x) else 0| ≤
      if OddGoldbach.rough y (A₀ + J * x) ∧ OddGoldbach.rough y (C₀ + C a * E * x)
      then (1 : ℝ) else 0 := by
    intro x _
    split_ifs
    · rw [abs_mul]
      exact (mul_le_mul (hb _) (mu_le _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · simp
  refine (sum_le_sum hpt).trans ?_
  rw [sum_boole]
  have hcard_eq :
      ((vectors m).filter fun x =>
        OddGoldbach.rough y (A₀ + J * x) ∧ OddGoldbach.rough y (C₀ + C a * E * x)).card =
      (sifted m y h (C (-a) * E * A₀) (E * J)).card := by
    refine card_bij (fun x _ => C (-a) * x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxm, hrA, hrC⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨scale_mem_vectors (-a) hxm, ?_, ?_⟩
      · have h1 : C (-a) * E * A₀ + E * J * (C (-a) * x) = C (-a) * (E * (A₀ + J * x)) := by ring
        rw [h1, rough_C_mul hna, rough_unit_factor hrE]
        exact hrA
      · have h2 : h - (C (-a) * E * A₀ + E * J * (C (-a) * x)) = J * (C₀ + C a * E * x) := by
          rw [C_neg]
          linear_combination -heq
        rw [h2, rough_unit_factor hrJ]
        exact hrC
    · intro x₁ _ x₂ _ he
      exact mul_left_cancel₀ (C_ne_zero.mpr hna) he
    · intro x' hx'
      obtain ⟨hx'm, hr1, hr2⟩ := mem_filter.mp hx'
      refine ⟨C (-a⁻¹) * x', mem_filter.mpr ⟨scale_mem_vectors (-a⁻¹) hx'm, ?_, ?_⟩, ?_⟩
      · have hxinv : C (-a) * (C (-a⁻¹) * x') = x' := by
          rw [← mul_assoc, ← C_mul, neg_mul_neg, mul_inv_cancel₀ ha, C_1, one_mul]
        have h1 : C (-a) * E * A₀ + E * J * x' = C (-a) * (E * (A₀ + J * (C (-a⁻¹) * x'))) := by
          conv_lhs => rw [← hxinv]
          ring
        rw [h1, rough_C_mul hna, rough_unit_factor hrE] at hr1
        exact hr1
      · have hxinv : C (-a) * (C (-a⁻¹) * x') = x' := by
          rw [← mul_assoc, ← C_mul, neg_mul_neg, mul_inv_cancel₀ ha, C_1, one_mul]
        have h2 : h - (C (-a) * E * A₀ + E * J * x') = J * (C₀ + C a * E * (C (-a⁻¹) * x')) := by
          conv_lhs => rw [← hxinv]
          rw [C_neg]
          linear_combination -heq
        rw [h2, rough_unit_factor hrJ] at hr2
        exact hr2
      · rw [← mul_assoc, ← C_mul, neg_mul_neg, mul_inv_cancel₀ ha, C_1, one_mul]
  rw [hcard_eq]
  have hsift := (le_abs_self _).trans
    (sifted_count m y 0 h (C (-a) * E * A₀) (E * J) hy hm (hrE.mul hrJ))
  linarith [hsift]

set_option maxHeartbeats 2000000 in
theorem dsw_realRow_all_odd (δ : ℝ) (hδ : 0 < δ) (L : ℕ) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ u v : ℕ, u ≤ v → 2 * v ≤ n → n ≤ (v - u) ^ 2 →
    let m := n - u - v
    4 * (v : ℝ) + δ * (n : ℝ) ≤ (n : ℝ) + (u : ℝ) →
    ∀ R : Finset (Poly × Poly),
    (∀ r ∈ R, r.1 ∈ monics v ∧ r.2 ∈ monics u ∧
      Squarefree r.1 ∧ Squarefree r.2 ∧ OddGoldbach.rough y r.1 ∧ OddGoldbach.rough y r.2 ∧
      IsCoprime r.1 h ∧ IsCoprime r.2 h ∧ IsCoprime r.1 r.2) →
    ∀ A₀ C₀ : Poly × Poly → Poly,
    (∀ r ∈ R, A₀ r ∈ monics (n - v) ∧ C₀ r ∈ monics (n - u) ∧
      r.2 * C₀ r = C a * r.1 * A₀ r + h) →
    ∀ b : Poly → ℝ, (∀ X, |b X| ≤ 1) →
    (∑ r ∈ R,
      |∑ x ∈ vectors m,
        let A := A₀ r + r.2 * x
        let C_val := C₀ r + C a * r.1 * x
        if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
        then b A * OddGoldbach.μ C_val else 0|) ≤
      (2 : ℝ) ^ L * κ ^ L * (R.card : ℝ) * (𝓺 : ℝ) ^ m * OddGoldbach.avoid y h +
      (𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) := by
  let A_coarse : ℕ := max 1 ⌈(20000 * (𝓹 : ℝ)) / δ⌉₊
  have hA : 0 < A_coarse := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hA_δ : 20000 * (𝓹 : ℝ) ≤ δ * (A_coarse : ℝ) := by
    have hceil : (20000 * (𝓹 : ℝ)) / δ ≤ (A_coarse : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rwa [div_le_iff₀ hδ, mul_comm (A_coarse : ℝ) δ] at hceil
  let K_cost : ℕ := 16 * A_coarse
  have hK : 0 < K_cost := by unfold K_cost; positivity
  let C_price : ℕ := Cost.marginalPrice K_cost
  obtain ⟨Q_rate, hQ_rate⟩ := Filter.eventually_atTop.mp (rate_enough C_price L hA)
  let Q_min : ℕ := max 3 (max (K_cost * (Cost.baseLength K_cost + 1)) Q_rate)
  refine ⟨1 / ((Q_min + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro κ hκ0 hκk
  set Q : ℕ := ⌊1 / κ⌋₊
  have hQ_ge : Q_min ≤ Q := by
    have hlt : ((Q_min + 1 : ℕ) : ℝ) < 1 / κ := by
      rw [lt_div_iff₀ hκ0]
      have hk' := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((Q_min + 1 : ℕ) : ℝ))).mp hκk
      linarith
    exact (Nat.le_succ Q_min).trans (Nat.le_floor hlt.le)
  have hQ3 : 3 ≤ Q := (le_max_left 3 _).trans hQ_ge
  have hQ_rate_le : Q_rate ≤ Q :=
    ((le_max_right _ Q_rate).trans (le_max_right 3 _)).trans hQ_ge
  have hQ_kbase : Cost.baseLength K_cost + 1 ≤ Q / K_cost := by
    rw [Nat.le_div_iff_mul_le hK, mul_comm]
    exact ((le_max_left _ Q_rate).trans (le_max_right 3 _)).trans hQ_ge
  have hk0 : 1 ≤ Q / (16 * A_coarse) := by change 1 ≤ Q / K_cost; omega
  have hk1 : Cost.baseLength (16 * A_coarse) ≤ Q / (16 * A_coarse) := by
    change Cost.baseLength K_cost ≤ Q / K_cost; omega
  have hQ_inv_le : 1 / (Q : ℝ) ^ L ≤ (2 : ℝ) ^ L * κ ^ L := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
    have h2 : 1 / κ ≤ 2 * (Q : ℝ) := by linarith
    have h3 : 1 / (Q : ℝ) ≤ 2 * κ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < Q)]
      have h2' := (div_le_iff₀ hκ0).mp h2
      linarith
    calc
      1 / (Q : ℝ) ^ L = (1 / (Q : ℝ)) ^ L := (one_div_pow (Q : ℝ) L).symm
      _ ≤ (2 * κ) ^ L := pow_le_pow_left₀ (by positivity) h3 L
      _ = (2 : ℝ) ^ L * κ ^ L := mul_pow 2 κ L
  have h_rate_Q : factorCap C_price Q * (rate 2 (Q / (16 * A_coarse)) + rate 2 (Q / (16 * A_coarse))) ≤
      (2 : ℝ) ^ L * κ ^ L := (hQ_rate Q hQ_rate_le).trans hQ_inv_le
  obtain ⟨j, hj⟩ := exists_flat (4 * A_coarse + 3) (rankFactor A_coarse) (Q / K_cost)
    (by unfold rankFactor; positivity) (positive_rate (Q / K_cost))
  let M_inv : ℕ := max ⌈1 / δ⌉₊ ⌈1 / κ⌉₊ + 1
  have h_ev : ∀ᶠ n : ℕ in atTop,
      FlexScale n A_coarse Q (fourth n) (Q / (16 * A_coarse))
        (⌊κ * (n : ℝ)⌋₊ / 5000) ⌊κ * (n : ℝ)⌋₊ (n / A_coarse) (16 * A_coarse) j ∧
      160000 * Q ≤ ⌊κ * (n : ℝ)⌋₊ / 5000 ∧
      (∀ {p_mult q_modes : ℝ} {f v s r h m T t y n_crit U M_cut : ℕ},
        0 ≤ p_mult → p_mult ≤ factorCap C_price Q → 0 ≤ q_modes →
        q_modes ≤ (𝓺 : ℝ) ^ Pick.width j →
        fourth n ≤ U → fourth n ≤ M_cut →
        f ≤ 8 * n → v ≤ 8 * n → s ≤ 8 * n → r ≤ 8 * n → h ≤ 8 * n → m ≤ 8 * n →
        T ≤ 8 * n → t ≤ 8 * n → y ≤ 8 * n → n_crit ≤ 8 * n →
        residueCost f v s r h m T t (fourth n) y n_crit p_mult q_modes +
          1 / (𝓺 : ℝ) ^ (14 * U) + (n : ℝ) / (𝓺 : ℝ) ^ M_cut ≤
          Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) ∧
      M_inv * (fourth n) ^ 2 ≤ n := by
    have ht : Tendsto (fun n : ℕ => ⌊κ * (n : ℝ)⌋₊ / 5000) atTop atTop :=
      (div_to_top 5000 (by decide)).comp (tendsto_floor_mul_atTop hκ0)
    filter_upwards [
      flex_scales hA hκ0 hQ3 hk0 hk1 j,
      ht.eventually (eventually_ge_atTop (160000 * Q)),
      exp_error_eventually (factorCap C_price Q) ((𝓺 : ℝ) ^ Pick.width j)
        (factor_nonneg _ _) (by positivity),
      fourth_small M_inv] with n h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h_ev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨p_scale, hQ_wide, h_err, _⟩ := hN n hn
  intro y a ha h hh0 hh_top u v huv h2v hsep m h4v R hR A₀ C₀ hAC b hb
  have hh_deg : h.natDegree ≤ n := h_natDegree_le hh_top
  have h_coarse_δ : 10000 * ((𝓹 : ℝ) * ((n / A_coarse : ℕ) : ℝ)) ≤ δ * (n : ℝ) := by
    have hdiv : (A_coarse : ℝ) * ((n / A_coarse : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.mul_div_le n A_coarse
    have hmul := mul_le_mul_of_nonneg_right hA_δ (Nat.cast_nonneg (n / A_coarse))
    nlinarith
  have h_coarse_30 : 30 * ((𝓹 : ℝ) * ((n / A_coarse : ℕ) : ℝ)) ≤ δ * (n : ℝ) := by
    have hp0 : (0 : ℝ) ≤ (𝓹 : ℝ) * ((n / A_coarse : ℕ) : ℝ) := by positivity
    linarith
  have hm_eq_real : (m : ℝ) + (u : ℝ) + (v : ℝ) = (n : ℝ) := by
    exact_mod_cast (show m + u + v = n by omega)
  have hvu_real : ((v - u : ℕ) : ℝ) = (v : ℝ) - (u : ℝ) := Nat.cast_sub huv
  have hsqrt_sep : u + Nat.sqrt n ≤ v := by
    have hsq : Nat.sqrt n ≤ v - u := by
      by_contra hlt
      have hs := Nat.sqrt_le n
      nlinarith
    omega
  have g_area : RowArea n u v m (u + m) (n - u) h.natDegree :=
    ⟨hh_deg, by omega, by omega, le_rfl, Nat.le_succ _, by omega, by omega, hsqrt_sep⟩
  have hex_params : ∃ (z : ℕ) (D₀ : Fin z → ℕ)
      (params : RowParameters D₀ u v m (n - u) y h.natDegree),
      params.scale ≤ (2 : ℝ) ^ L * κ ^ L ∧
      params.leakage + 1 / (𝓺 : ℝ) ^ (14 * params.U) ≤
        Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) := by
    rcases le_or_gt ((𝓹 - 1) * (v - u) + 30 * (𝓹 * (n / A_coarse))) m with hr | hr
    · have g_reg : Region n A_coarse u v m (u + m) (n - u) h.natDegree :=
        ⟨g_area.target, g_area.exterior, g_area.free, g_area.left, g_area.left',
          g_area.right, g_area.right', g_area.separated, hr⟩
      obtain ⟨s, c_len, d, n_crit, w⟩ := choose_lengths g_reg p_scale.coarse p_scale.positive
      obtain ⟨z, D₀, hd, q⟩ := p_scale.choose_slots g_area w
      have hRare := q.rare_total
        (by have := p_scale.sparse; have := p_scale.cutoff; have := w.offset; omega)
        (fixedMod_monic j) rfl (fun _ he hk hr' => p_scale.supplies g_area w he hk hr')
      let params := FlexScale.params hd q hj p_scale g_area w hRare
      have hM : params.multiplier ≤ factorCap C_price Q := p_scale.cap w
      refine ⟨z, D₀, params, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right hM
          (add_nonneg (positive_rate _).le (positive_rate _).le)).trans h_rate_Q
      · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := p_scale.maximums g_area w
        have hy_max := p_scale.ymax
        have hstep : params.leakage + 1 / (𝓺 : ℝ) ^ (14 * params.U) +
            (n : ℝ) / (𝓺 : ℝ) ^ fourth n ≤
            Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) :=
          h_err params.multiplier_nonneg hM (Nat.cast_nonneg _)
            (p_scale.power_bound w) p_scale.height le_rfl
            (by omega) (by omega) h₃ h₄ h₀ (by omega) h₁ h₂ (by omega) w.max
        have hnn : (0 : ℝ) ≤ (n : ℝ) / (𝓺 : ℝ) ^ fourth n := by positivity
        linarith
    · have hp5 : 5 ≤ 𝓹 := by
        rcases eq_or_ne 𝓹 3 with hp3 | hne3
        · exfalso
          have hr_real : (m : ℝ) < (((𝓹 - 1) * (v - u) + 30 * (𝓹 * (n / A_coarse)) : ℕ) : ℝ) := by
            exact_mod_cast hr
          rw [hp3] at hr_real h_coarse_30
          push_cast at hr_real
          rw [hvu_real] at hr_real
          have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
          linarith
        · obtain ⟨k_odd, hk_odd⟩ := char_odd
          have hge := char_ge
          omega
      have hm_wide : 3 * (v - u) + u + 10000 * (𝓹 * (n / A_coarse)) ≤ m := by
        have hreal : ((3 * (v - u) + u + 10000 * (𝓹 * (n / A_coarse)) : ℕ) : ℝ) ≤ (m : ℝ) := by
          push_cast
          rw [hvu_real]
          linarith [hm_eq_real, h_coarse_δ, h4v]
        exact_mod_cast hreal
      obtain ⟨r_slot, hc⟩ := Wide.slots_exist p_scale.positive
        ((Nat.le_add_left _ _).trans hm_wide) hr
      obtain ⟨s, c_len, d, n_crit, w⟩ := Wide.wide_lengths g_area p_scale.positive hc
      obtain ⟨z, D₀, hd, q⟩ := p_scale.choose_slots g_area w
      have hRare := flex_wide_available hp5 g_area p_scale hQ_wide hm_wide hc w q
      let params := FlexScale.params hd q hj p_scale g_area w hRare
      have hM : params.multiplier ≤ factorCap C_price Q := p_scale.cap w
      refine ⟨z, D₀, params, ?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right hM
          (add_nonneg (positive_rate _).le (positive_rate _).le)).trans h_rate_Q
      · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := p_scale.maximums g_area w
        have hy_max := p_scale.ymax
        have hstep : params.leakage + 1 / (𝓺 : ℝ) ^ (14 * params.U) +
            (n : ℝ) / (𝓺 : ℝ) ^ fourth n ≤
            Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) :=
          h_err params.multiplier_nonneg hM (Nat.cast_nonneg _)
            (p_scale.power_bound w) p_scale.height le_rfl
            (by omega) (by omega) h₃ h₄ h₀ (by omega) h₁ h₂ (by omega) w.max
        have hnn : (0 : ℝ) ≤ (n : ℝ) / (𝓺 : ℝ) ^ fourth n := by positivity
        linarith
  obtain ⟨z, D₀, params, h_scale_le, h_err_le⟩ := hex_params
  have h_valid : ∀ r ∈ R,
      GenValid r.1 r.2 h (C (-a) * A₀ r) (C₀ r) u v m (n - u) y := by
    intro r hr_mem
    obtain ⟨hr1, hr2, hsq1, hsq2, hre, hrj, hcop1, hcop2, hsep12⟩ := hR r hr_mem
    obtain ⟨hA0, hC0, heq_r⟩ := hAC r hr_mem
    rw [mem_monics] at hr1 hr2 hA0 hC0
    have hum : n - v = u + m := by omega
    rw [hum] at hA0
    refine ⟨hr1, hr2, scaled_monic_mem_vectors_succ (-a) hA0, hC0, ?_,
      hsq1, hsq2, hre, hrj, hcop1, hcop2, hsep12⟩
    rw [C_neg]
    linear_combination heq_r
  have hsum_eq :
      (∑ r ∈ R,
        |∑ x ∈ vectors m,
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C a * r.1 * x
          if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
          then b A * OddGoldbach.μ C_val else 0|) =
      ∑ r ∈ R, onPair h (fun r => C (-a) * A₀ r) C₀ m y
        (fun _ X => (b (C (-a⁻¹) * X) : ℂ)) (fun _ => 0) r := by
    refine sum_congr rfl fun r hr => ?_
    have hv_r := h_valid r hr
    exact realRow_eq_inner_sum ha hv_r.left hv_r.re hv_r.rj hv_r.second g_area.right (hAC r hr).2.2 b
  rw [hsum_eq]
  have hw_le : ∀ (_ X : Poly), ‖(b (C (-a⁻¹) * X) : ℂ)‖ ≤ 1 := fun _ X => by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hb _
  have h_est := gen_estimate params g_area.right h_scale_le h_err_le
    hh0 rfl h_valid hw_le (fun _ => 0)
  have hmvu : m + v + u = n := by omega
  rw [hmvu] at h_est
  refine h_est.trans_eq ?_
  ring

theorem rpow_tenth_eventually (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + (n : ℝ) ^ 2) * (4 * (n : ℝ) ^ 2) *
        Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) ≤ C := by
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / C)
  have hKpos : 1 ≤ K := by
    have : (0 : ℝ) < 8 / C := by positivity
    have : (0 : ℝ) < (K : ℝ) := this.trans hK
    exact_mod_cast this
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (exp_eventually (K * 40 ^ 40) 40)
  let N₀ : ℕ := max 1 ((20 * (max M₀ 1 + 1)) ^ 10)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
  set s : ℝ := (1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)
  set m : ℕ := ⌊s⌋₊
  have hm_ge : max M₀ 1 ≤ m := by
    apply Nat.le_floor
    have hpow : (((20 * (max M₀ 1 + 1)) ^ 10 : ℕ) : ℝ) ≤ (n : ℝ) :=
      by exact_mod_cast (le_max_right 1 _).trans hn
    have h1 : (20 * ((max M₀ 1 : ℕ) : ℝ) + 20) ≤ Real.rpow (n : ℝ) (1 / 10 : ℝ) := by
      have hbase : 0 ≤ (20 * ((max M₀ 1 : ℕ) : ℝ) + 20) := by positivity
      calc
        (20 * ((max M₀ 1 : ℕ) : ℝ) + 20)
            = (((20 * ((max M₀ 1 : ℕ) : ℝ) + 20) ^ ((10 : ℕ) : ℝ)) ^ (1 / 10 : ℝ)) := by
              rw [← Real.rpow_mul hbase]; norm_num
        _ = ((20 * ((max M₀ 1 : ℕ) : ℝ) + 20) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
              rw [Real.rpow_natCast]
        _ ≤ Real.rpow (n : ℝ) (1 / 10 : ℝ) := by
              apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
              have hcast : (((20 * (max M₀ 1 + 1)) ^ 10 : ℕ) : ℝ) =
                  (20 * ((max M₀ 1 : ℕ) : ℝ) + 20) ^ (10 : ℕ) := by push_cast; ring
              rw [← hcast]
              exact hpow
    dsimp only [s]
    linarith
  have hm_le_s : (m : ℝ) ≤ s :=
    Nat.floor_le (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hs_lt : s < (m : ℝ) + 1 := Nat.lt_floor_add_one s
  have hn_le_m : (n : ℝ) ≤ (40 * (m : ℝ)) ^ 10 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right M₀ 1).trans hm_ge
    have hr : Real.rpow (n : ℝ) (1 / 10 : ℝ) ≤ 40 * (m : ℝ) := by dsimp only [s] at hs_lt; linarith
    calc
      (n : ℝ) = ((n : ℝ) ^ (1 / 10 : ℝ)) ^ ((10 : ℕ) : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
      _ ≤ (40 * (m : ℝ)) ^ ((10 : ℕ) : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hr (by norm_num)
      _ = (40 * (m : ℝ)) ^ 10 := Real.rpow_natCast _ 10
  have hn4 : ((n : ℝ) + (n : ℝ) ^ 2) * (4 * (n : ℝ) ^ 2) ≤ 8 * (n : ℝ) ^ 4 := by
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hexp : (K : ℝ) * (40 * (m : ℝ)) ^ 40 ≤ (𝓺 : ℝ) ^ m := by
    have hnat := hM₀ m ((le_max_left M₀ 1).trans hm_ge)
    have hreal : ((K * 40 ^ 40 * m ^ 40 : ℕ) : ℝ) ≤ ((𝓺 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hreal
    linarith [show (K : ℝ) * (40 * (m : ℝ)) ^ 40 = (K : ℝ) * 40 ^ 40 * (m : ℝ) ^ 40 by ring]
  have hrpow_le : Real.rpow (𝓺 : ℝ) (-s) ≤ 1 / (𝓺 : ℝ) ^ m := by
    calc
      Real.rpow (𝓺 : ℝ) (-s) ≤ Real.rpow (𝓺 : ℝ) (-(m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le order_gt_one_real.le (neg_le_neg hm_le_s)
      _ = ((𝓺 : ℝ) ^ (m : ℝ))⁻¹ := Real.rpow_neg (by positivity) _
      _ = 1 / (𝓺 : ℝ) ^ m := by rw [Real.rpow_natCast, one_div]
  have hqpos : (0 : ℝ) < (𝓺 : ℝ) ^ m := by positivity
  have hK8 : 8 / (K : ℝ) ≤ C := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ hC).mp hK
    linarith
  calc
    ((n : ℝ) + (n : ℝ) ^ 2) * (4 * (n : ℝ) ^ 2) * Real.rpow (𝓺 : ℝ) (-s)
        ≤ (8 * (n : ℝ) ^ 4) * (1 / (𝓺 : ℝ) ^ m) :=
          mul_le_mul hn4 hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    _ ≤ (8 * ((40 * (m : ℝ)) ^ 10) ^ 4) * (1 / (𝓺 : ℝ) ^ m) := by
          gcongr
    _ = 8 * (40 * (m : ℝ)) ^ 40 / (𝓺 : ℝ) ^ m := by ring
    _ ≤ 8 / (K : ℝ) := by
          rw [div_le_div_iff₀ hqpos (by positivity)]
          linarith [hexp]
    _ ≤ C := hK8

set_option maxHeartbeats 2000000 in
theorem single_row_total_bound (d u U ε : ℝ)
    (hd0 : 0 < d) (hu0 : 0 ≤ u) (huU : u < U) (hU : U < 1 / 2)
    (h4d : 4 * d < 1 + u) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ f : Multiset ℕ → ℝ, (∀ t, |f t| ≤ 1) →
    |∑ v ∈ primeDegRange d y n,
      ∑ u' ∈ (degRange u U n).filter (fun u' => u' ≤ v),
        relaxedCell d y n a h f v u'| ≤
      ε * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  have hd_lt : d < 3 / 8 := by linarith
  let δ : ℝ := 1 + u - 4 * d
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨k_row, hk_row, hrow_main⟩ := dsw_realRow_all_odd δ hδ 5
  let k : ℝ := min (min k_row (1 / 40)) (min 1 (ε / 1000))
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_row : κ < k_row := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_40 : κ < 1 / 40 := hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_1 : κ ≤ 1 := hκk.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_ε : κ < ε / 1000 := hκk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N_row, hN_row⟩ := hrow_main κ hκ0 hκ_row
  have hC_exp : 0 < (ε / 4) * κ ^ 2 * (euler 1) ^ 2 := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨N_exp, hN_exp⟩ := Filter.eventually_atTop.mp (rpow_tenth_eventually _ hC_exp)
  let N_near : ℕ := ⌈((1 + rate 2 0) * 16 / (ε * κ ^ 4)) ^ 2⌉₊ + 1
  let N_y : ℕ := max (⌈4 / κ ^ 2⌉₊ + 1) (max (⌈2 / κ⌉₊ + 1) 100)
  refine ⟨max (max N_row N_exp) (max N_near N_y), fun n hn => ?_⟩
  have hn_row : N_row ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_exp : N_exp ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_near : N_near ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_y : N_y ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn100 : 100 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_y
  have hn1 : 1 ≤ n := by omega
  intro y a ha h hh0 hh_top f hf
  have hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := by
    apply half_kappa_n_le_y hκ0
    have h1 : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ⌈2 / κ⌉₊ + 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_y
    exact h1.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
  have hy1 : 1 ≤ y := by
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by
      have h1 : 2 / κ ≤ (n : ℝ) := by
        have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : ⌈2 / κ⌉₊ + 1 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_y
        exact hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
      rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith)
  have hyn : y ≤ n := by
    have hle : κ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  have hy_sq_ge : n ≤ y ^ 2 := by
    have h4 : 4 / κ ^ 2 ≤ (n : ℝ) := by
      have hc : 4 / κ ^ 2 ≤ (⌈4 / κ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ⌈4 / κ ^ 2⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
      exact hc.trans (by exact_mod_cast (show ⌈4 / κ ^ 2⌉₊ ≤ n by omega))
    have h1 : (4 : ℝ) ≤ κ ^ 2 * (n : ℝ) := by rwa [div_le_iff₀ (by positivity), mul_comm] at h4
    have h2 : (n : ℝ) ≤ ((κ / 2) * (n : ℝ)) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have h3 : (n : ℝ) ≤ (y : ℝ) ^ 2 := h2.trans (pow_le_pow_left₀ (by positivity) hy_half 2)
    exact_mod_cast h3
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  have hny : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by
    rw [div_le_div_iff₀ hy_pos hκ0]
    linarith [hy_half]
  have hn2y2 : (n : ℝ) ^ 2 / (y : ℝ) ^ 2 ≤ 4 / κ ^ 2 := by
    calc
      (n : ℝ) ^ 2 / (y : ℝ) ^ 2 = ((n : ℝ) / (y : ℝ)) ^ 2 := (div_pow _ _ 2).symm
      _ ≤ (2 / κ) ^ 2 := pow_le_pow_left₀ (by positivity) hny 2
      _ = 4 / κ ^ 2 := by ring
  have hcell_near : ∀ v ∈ primeDegRange d y n,
      ∀ u' ∈ ((degRange u U n).filter fun u' => u' ≤ v).filter fun u' => ¬ n ≤ (v - u') ^ 2,
      |relaxedCell d y n a h f v u'| ≤
        (1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by
    intro v hv u' hu'
    obtain ⟨hu'1, hnotfar⟩ := mem_filter.mp hu'
    obtain ⟨hu'deg, huv⟩ := mem_filter.mp hu'1
    have hvy : y < v := (mem_Ioo.mp (mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (mem_filter.mp hv).2
    have hu'pos : 0 < u' := by
      by_contra h0
      have hu0' : u' = 0 := by omega
      apply hnotfar
      rw [hu0', Nat.sub_zero]
      exact hy_sq_ge.trans (Nat.pow_le_pow_left (by omega) 2)
    have huv_le : u' + v ≤ n := by
      have h1 : (2 * v : ℝ) < (n : ℝ) := by nlinarith
      have h2 : 2 * v < n := by exact_mod_cast h1
      omega
    have hm_sift : 3 + 8 * y ≤ n - u' - v := by
      have h1 : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
      have h2 : (3 : ℝ) + 8 * (y : ℝ) ≤ (n : ℝ) - (u' : ℝ) - (v : ℝ) := by
        have huvr : (u' : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
        have hn100' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
        nlinarith
      have h3 : ((3 + 8 * y + u' + v : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
      have h4 : 3 + 8 * y + u' + v ≤ n := by exact_mod_cast h3
      omega
    have hch : ∀ r : Poly × Poly, ∃ p1 p2 : Poly,
        r ∈ activeA y n v u' a h → (p1, p2) ∈ originA a h r.1 r.2 (n - v) (n - u') := by
      intro r
      by_cases hr : r ∈ activeA y n v u' a h
      · obtain ⟨⟨p1, p2⟩, hp⟩ := (mem_filter.mp hr).2
        exact ⟨p1, p2, fun _ => hp⟩
      · exact ⟨0, 0, fun hm => (hr hm).elim⟩
    choose A₀ C₀ hAC using hch
    rw [relaxedCell_eq_activeA ha hvy huv_le f A₀ C₀ (fun r hr => hAC r hr)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ r ∈ activeA y n v u' a h,
        |∑ x ∈ vectors (n - u' - v),
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C a * r.1 * x
          if OddGoldbach.rough y A ∧ OddGoldbach.rough y C_val
          then shareW d n f v A * OddGoldbach.μ C_val else 0| ≤
        (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h * (1 + rate 2 0) := by
      intro r hr
      obtain ⟨hE, hD⟩ := mem_product.mp (mem_filter.mp hr).1
      exact near_inner_bound ha hy1 hm_sift (Pick.prime_rough (mem_filter.mp hE).1 hvy)
        (Slice.marks_rough hD) (mem_filter.mp (hAC r hr)).2 (shareW_abs_le hf v)
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard_R : ((activeA y n v u' a h).card : ℝ) ≤ (𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2 := by
      have hsub : activeA y n v u' a h ⊆ Slice.outer v h ×ˢ Slice.marks y u' h := filter_subset _ _
      have hnat : (activeA y n v u' a h).card ≤ (Slice.outer v h).card * (Slice.marks y u' h).card :=
        (card_le_card hsub).trans_eq (card_product _ _)
      have hE_c : ((Slice.outer v h).card : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) := by
        have h1 : ((Slice.outer v h).card : ℝ) ≤ ((primes v).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card (filter_subset _ _))
        have h2 := duo_primes (by omega : 0 < v)
        have h3 : (𝓺 : ℝ) ^ v / (v : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hy_pos (by exact_mod_cast hvy.le)
        exact h1.trans (h2.trans h3)
      have hD_c := Slice.marks_size h (by omega : 0 < y) hu'pos
      have hcast : ((activeA y n v u' a h).card : ℝ) ≤
          ((Slice.outer v h).card : ℝ) * ((Slice.marks y u' h).card : ℝ) := by exact_mod_cast hnat
      refine hcast.trans ((mul_le_mul hE_c hD_c (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
      rw [pow_add]
      ring
    have hpow : (𝓺 : ℝ) ^ (v + u') * (𝓺 : ℝ) ^ (n - u' - v) = (𝓺 : ℝ) ^ n := by
      rw [← pow_add, show v + u' + (n - u' - v) = n by omega]
    have hnn : 0 ≤ (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h * (1 + rate 2 0) :=
      mul_nonneg (mul_nonneg (by positivity) (avoid_positive y h).le)
        (add_nonneg zero_le_one (positive_rate 0).le)
    refine (mul_le_mul_of_nonneg_right hcard_R hnn).trans_eq ?_
    rw [div_mul_eq_mul_div, ← mul_assoc, ← mul_assoc, hpow]
    ring
  have hcell_far : ∀ v ∈ primeDegRange d y n,
      ∀ u' ∈ ((degRange u U n).filter fun u' => u' ≤ v).filter fun u' => n ≤ (v - u') ^ 2,
      |relaxedCell d y n a h f v u'| ≤
        (if u' = 0 then (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
         else (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        (𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) := by
    intro v hv u' hu'
    obtain ⟨hu'1, hfar⟩ := mem_filter.mp hu'
    obtain ⟨hu'deg, huv⟩ := mem_filter.mp hu'1
    have hvy : y < v := (mem_Ioo.mp (mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (mem_filter.mp hv).2
    have hu'lo : u * (n : ℝ) ≤ (u' : ℝ) := (mem_filter.mp hu'deg).2.1
    have h2v : 2 * v ≤ n := by
      have h1 : (2 * v : ℝ) < (n : ℝ) := by nlinarith
      exact_mod_cast h1.le
    have huv_le : u' + v ≤ n := by omega
    have h4v : 4 * (v : ℝ) + δ * (n : ℝ) ≤ (n : ℝ) + (u' : ℝ) := by
      unfold δ
      nlinarith
    have hch : ∀ r : Poly × Poly, ∃ p1 p2 : Poly,
        r ∈ activeA y n v u' a h → (p1, p2) ∈ originA a h r.1 r.2 (n - v) (n - u') := by
      intro r
      by_cases hr : r ∈ activeA y n v u' a h
      · obtain ⟨⟨p1, p2⟩, hp⟩ := (mem_filter.mp hr).2
        exact ⟨p1, p2, fun _ => hp⟩
      · exact ⟨0, 0, fun hm => (hr hm).elim⟩
    choose A₀ C₀ hAC using hch
    rw [relaxedCell_eq_activeA ha hvy huv_le f A₀ C₀ (fun r hr => hAC r hr)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hR_hyp : ∀ r ∈ activeA y n v u' a h,
        r.1 ∈ monics v ∧ r.2 ∈ monics u' ∧ Squarefree r.1 ∧ Squarefree r.2 ∧
        OddGoldbach.rough y r.1 ∧ OddGoldbach.rough y r.2 ∧
        IsCoprime r.1 h ∧ IsCoprime r.2 h ∧ IsCoprime r.1 r.2 := by
      intro r hr
      obtain ⟨hE, hD⟩ := mem_product.mp (mem_filter.mp hr).1
      have hEp := mem_primes.mp (mem_filter.mp hE).1
      have hDm := Pattern.Degree.mem_modelSet.mp (mem_filter.mp hD).1
      refine ⟨mem_monics.mpr ⟨hEp.1, hEp.2.2⟩, mem_monics.mpr ⟨hDm.1, hDm.2.1⟩,
        hEp.2.1.squarefree,
        (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hDm.1.ne_zero).mpr hDm.2.2.2,
        Pick.prime_rough (mem_filter.mp hE).1 hvy, hDm.2.2.1,
        (mem_filter.mp hE).2, (mem_filter.mp hD).2,
        coprime_of_originA hE (mem_filter.mp (hAC r hr)).2⟩
    have hAC_hyp : ∀ r ∈ activeA y n v u' a h,
        A₀ r ∈ monics (n - v) ∧ C₀ r ∈ monics (n - u') ∧
        r.2 * C₀ r = C a * r.1 * A₀ r + h := by
      intro r hr
      obtain ⟨hm, he⟩ := mem_filter.mp (hAC r hr)
      obtain ⟨h1, h2⟩ := mem_product.mp hm
      exact ⟨h1, h2, he⟩
    have hrow := hN_row n hn_row a ha h hh0 hh_top u' v huv h2v hfar h4v
      (activeA y n v u' a h) hR_hyp A₀ C₀ hAC_hyp (shareW d n f v) (shareW_abs_le hf v)
    refine hrow.trans ?_
    refine add_le_add ?_ le_rfl
    have hE_c : ((Slice.outer v h).card : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) := by
      have h1 : ((Slice.outer v h).card : ℝ) ≤ ((primes v).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      have h2 := duo_primes (by omega : 0 < v)
      have h3 : (𝓺 : ℝ) ^ v / (v : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hy_pos (by exact_mod_cast hvy.le)
      exact h1.trans (h2.trans h3)
    have hsub : activeA y n v u' a h ⊆ Slice.outer v h ×ˢ Slice.marks y u' h := filter_subset _ _
    have hnat : (activeA y n v u' a h).card ≤ (Slice.outer v h).card * (Slice.marks y u' h).card :=
      (card_le_card hsub).trans_eq (card_product _ _)
    have hcast : ((activeA y n v u' a h).card : ℝ) ≤
        ((Slice.outer v h).card : ℝ) * ((Slice.marks y u' h).card : ℝ) := by exact_mod_cast hnat
    have hpow : (𝓺 : ℝ) ^ (v + u') * (𝓺 : ℝ) ^ (n - u' - v) = (𝓺 : ℝ) ^ n := by
      rw [← pow_add, show v + u' + (n - u' - v) = n by omega]
    by_cases hu0' : u' = 0
    · rw [ite_eq_left hu0']
      have hD0 : ((Slice.marks y u' h).card : ℝ) ≤ 1 := by
        have hsub0 : Slice.marks y u' h ⊆ monics 0 := fun D hD =>
          mem_monics.mpr (hu0' ▸ Slice.marks_monic hD)
        have hc0 : (Slice.marks y u' h).card ≤ 1 := (card_le_card hsub0).trans_eq (by rw [card_monics, pow_zero])
        exact_mod_cast hc0
      have hR0 : ((activeA y n v u' a h).card : ℝ) ≤ (𝓺 : ℝ) ^ v / (y : ℝ) := by
        refine hcast.trans ((mul_le_mul hE_c hD0 (Nat.cast_nonneg _) (by positivity)).trans_eq (mul_one _))
      have hpow0 : (𝓺 : ℝ) ^ v * (𝓺 : ℝ) ^ (n - u' - v) = (𝓺 : ℝ) ^ n := by
        rw [← pow_add, show v + (n - u' - v) = n by omega]
      calc
        (2 : ℝ) ^ 5 * κ ^ 5 * ((activeA y n v u' a h).card : ℝ) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h
            ≤ (2 : ℝ) ^ 5 * κ ^ 5 * ((𝓺 : ℝ) ^ v / (y : ℝ)) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (2 : ℝ) ^ 5 * κ ^ 5 * ((𝓺 : ℝ) ^ v * (𝓺 : ℝ) ^ (n - u' - v)) * OddGoldbach.avoid y h / (y : ℝ) := by ring
        _ = (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) := by rw [hpow0]
    · rw [ite_eq_right hu0']
      have hD_c := Slice.marks_size h (by omega : 0 < y) (Nat.pos_of_ne_zero hu0')
      have hR1 : ((activeA y n v u' a h).card : ℝ) ≤ (𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2 := by
        refine hcast.trans ((mul_le_mul hE_c hD_c (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
        rw [pow_add]; ring
      calc
        (2 : ℝ) ^ 5 * κ ^ 5 * ((activeA y n v u' a h).card : ℝ) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h
            ≤ (2 : ℝ) ^ 5 * κ ^ 5 * ((𝓺 : ℝ) ^ (v + u') / (y : ℝ) ^ 2) * (𝓺 : ℝ) ^ (n - u' - v) * OddGoldbach.avoid y h := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (2 : ℝ) ^ 5 * κ ^ 5 * ((𝓺 : ℝ) ^ (v + u') * (𝓺 : ℝ) ^ (n - u' - v)) * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by ring
        _ = (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 := by rw [hpow]
  have hsplit :
      |∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ (degRange u U n).filter (fun u' => u' ≤ v), relaxedCell d y n a h f v u'| ≤
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ ((degRange u U n).filter fun u' => u' ≤ v).filter (fun u' => ¬ n ≤ (v - u') ^ 2),
          |relaxedCell d y n a h f v u'|) +
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ ((degRange u U n).filter fun u' => u' ≤ v).filter (fun u' => n ≤ (v - u') ^ 2),
          |relaxedCell d y n a h f v u'|) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [← sum_filter_add_sum_filter_not ((degRange u U n).filter fun u' => u' ≤ v)
      (fun u' => n ≤ (v - u') ^ 2), add_comm]
    exact (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))
  have hV_card : ((primeDegRange d y n).card : ℝ) ≤ (n : ℝ) := by
    have hsub : primeDegRange d y n ⊆ range n := fun v hv =>
      mem_range.mpr (mem_Ioo.mp (mem_filter.mp hv).1).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_range n)
  have hnear_tot :
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ ((degRange u U n).filter fun u' => u' ≤ v).filter (fun u' => ¬ n ≤ (v - u') ^ 2),
          |relaxedCell d y n a h f v u'|) ≤
      (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hinner : ∀ v ∈ primeDegRange d y n,
        (∑ u' ∈ ((degRange u U n).filter fun u' => u' ≤ v).filter (fun u' => ¬ n ≤ (v - u') ^ 2),
          |relaxedCell d y n a h f v u'|) ≤
        ((Nat.sqrt n : ℝ) + 1) * ((1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
      intro v hv
      refine (sum_le_sum fun u' hu' => hcell_near v hv u' hu').trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hsub : (((degRange u U n).filter fun u' => u' ≤ v).filter fun u' => ¬ n ≤ (v - u') ^ 2) ⊆
          Icc (v - Nat.sqrt n) v := by
        intro u' hu'
        obtain ⟨hu'1, hnf⟩ := mem_filter.mp hu'
        have huv : u' ≤ v := (mem_filter.mp hu'1).2
        have hlt : v - u' ≤ Nat.sqrt n := by
          by_contra hgt
          apply hnf
          have h1 : Nat.sqrt n + 1 ≤ v - u' := by omega
          exact (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left h1 2)
        exact mem_Icc.mpr ⟨by omega, huv⟩
      have hcard : ((((degRange u U n).filter fun u' => u' ≤ v).filter fun u' => ¬ n ≤ (v - u') ^ 2).card : ℝ) ≤
          (Nat.sqrt n : ℝ) + 1 := by
        have hnat : (((degRange u U n).filter fun u' => u' ≤ v).filter fun u' => ¬ n ≤ (v - u') ^ 2).card ≤
            Nat.sqrt n + 1 := by
          refine (card_le_card hsub).trans ?_
          rw [Nat.card_Icc]
          omega
        exact_mod_cast hnat
      have hnn : 0 ≤ (1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (add_nonneg zero_le_one (positive_rate 0).le) (by positivity))
          (avoid_positive y h).le) (by positivity)
      exact mul_le_mul_of_nonneg_right hcard hnn
    refine (sum_le_sum hinner).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcoeff : (n : ℝ) * ((Nat.sqrt n : ℝ) + 1) * (1 + rate 2 0) / (y : ℝ) ^ 2 ≤
        (ε / 2) * κ ^ 2 := by
      have hsq : (Nat.sqrt n : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by
        have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
          exact_mod_cast Nat.sqrt_le n
        have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]
          exact_mod_cast hn1
        linarith
      have hrtn : (1 + rate 2 0) * 16 / (ε * κ ^ 4) ≤ Real.sqrt (n : ℝ) := by
        have hr0 := (positive_rate 0).le
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg _)]
        have hc : ((1 + rate 2 0) * 16 / (ε * κ ^ 4)) ^ 2 ≤ (N_near : ℝ) := by
          dsimp only [N_near]
          push_cast
          linarith [Nat.le_ceil (((1 + rate 2 0) * 16 / (ε * κ ^ 4)) ^ 2)]
        exact hc.trans (by exact_mod_cast hn_near)
      have hdiv_sq : (n : ℝ) * Real.sqrt (n : ℝ) / (y : ℝ) ^ 2 ≤
          4 / (κ ^ 2 * Real.sqrt (n : ℝ)) := by
        have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc
          (n : ℝ) * Real.sqrt (n : ℝ) / (y : ℝ) ^ 2
              = ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) / Real.sqrt (n : ℝ) := by
                field_simp
                nlinarith [hrt_sq]
          _ ≤ (4 / κ ^ 2) / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right hn2y2 hrt_pos.le
          _ = 4 / (κ ^ 2 * Real.sqrt (n : ℝ)) := by rw [div_div]
      have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      calc
        (n : ℝ) * ((Nat.sqrt n : ℝ) + 1) * (1 + rate 2 0) / (y : ℝ) ^ 2
            ≤ (n : ℝ) * (2 * Real.sqrt (n : ℝ)) * (1 + rate 2 0) / (y : ℝ) ^ 2 := by
              have hr0 := (positive_rate 0).le
              gcongr
        _ = 2 * (1 + rate 2 0) * ((n : ℝ) * Real.sqrt (n : ℝ) / (y : ℝ) ^ 2) := by ring
        _ ≤ 2 * (1 + rate 2 0) * (4 / (κ ^ 2 * Real.sqrt (n : ℝ))) := by
              have hr0 := (positive_rate 0).le
              gcongr
        _ = 8 * (1 + rate 2 0) / (κ ^ 2 * Real.sqrt (n : ℝ)) := by ring
        _ ≤ (ε / 2) * κ ^ 2 := by
              rw [div_le_iff₀ (by positivity)]
              have hmul := (div_le_iff₀ (by positivity : 0 < ε * κ ^ 4)).mp hrtn
              linarith [show (ε / 2) * κ ^ 2 * (κ ^ 2 * Real.sqrt (n : ℝ)) =
                (Real.sqrt (n : ℝ) * (ε * κ ^ 4)) / 2 by ring]
    have hnn1 : 0 ≤ ((Nat.sqrt n : ℝ) + 1) * ((1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) :=
      mul_nonneg (by positivity) (div_nonneg (mul_nonneg (mul_nonneg
        (add_nonneg zero_le_one (positive_rate 0).le) (by positivity)) (avoid_positive y h).le) (by positivity))
    calc
      ((primeDegRange d y n).card : ℝ) *
          (((Nat.sqrt n : ℝ) + 1) * ((1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2))
          ≤ (n : ℝ) * (((Nat.sqrt n : ℝ) + 1) * ((1 + rate 2 0) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hV_card hnn1
      _ = ((n : ℝ) * ((Nat.sqrt n : ℝ) + 1) * (1 + rate 2 0) / (y : ℝ) ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by ring
      _ ≤ ((ε / 2) * κ ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (by positivity) (avoid_positive y h).le)
      _ ≤ ((ε / 2) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have hfar_tot :
      (∑ v ∈ primeDegRange d y n,
        ∑ u' ∈ ((degRange u U n).filter fun u' => u' ≤ v).filter (fun u' => n ≤ (v - u') ^ 2),
          |relaxedCell d y n a h f v u'|) ≤
      (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hinner : ∀ v ∈ primeDegRange d y n,
        (∑ u' ∈ ((degRange u U n).filter fun u' => u' ≤ v).filter (fun u' => n ≤ (v - u') ^ 2),
          |relaxedCell d y n a h f v u'|) ≤
        (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
        (n : ℝ) * ((2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        ((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
      intro v hv
      set S := ((degRange u U n).filter fun u' => u' ≤ v).filter fun u' => n ≤ (v - u') ^ 2
      refine (sum_le_sum fun u' hu' => hcell_far v hv u' hu').trans ?_
      rw [sum_add_distrib]
      have hpart1 :
          (∑ u' ∈ S,
            if u' = 0 then (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
            else (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
          (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
          (n : ℝ) * ((2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
        rw [← sum_filter_add_sum_filter_not S (fun u' => u' = 0)]
        have h0_le :
            (∑ u' ∈ S.filter (fun u' => u' = 0),
              if u' = 0 then (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
            (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) := by
          have hc0 : (S.filter (fun u' => u' = 0)).card ≤ 1 :=
            card_le_one.mpr fun x hx z hz => (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
          have hsum0 : (∑ u' ∈ S.filter (fun u' => u' = 0),
              if u' = 0 then (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) =
              ((S.filter (fun u' => u' = 0)).card : ℝ) *
                ((2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun u' hu' => ite_eq_left (mem_filter.mp hu').2
          rw [hsum0]
          exact mul_le_of_le_one_left (div_nonneg (mul_nonneg (by positivity) (avoid_positive y h).le) hy_pos.le)
            (by exact_mod_cast hc0)
        have hpos_le :
            (∑ u' ∈ S.filter (fun u' => ¬ u' = 0),
              if u' = 0 then (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) ≤
            (n : ℝ) * ((2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
          have hsub : S.filter (fun u' => ¬ u' = 0) ⊆ Icc 1 n := by
            intro u' hu'
            obtain ⟨hu'S, hne0⟩ := mem_filter.mp hu'
            have hu'r : u' < n + 1 := mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hu'S).1).1).1
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          have hc1 : ((S.filter (fun u' => ¬ u' = 0)).card : ℝ) ≤ (n : ℝ) := by
            have hnat : (S.filter (fun u' => ¬ u' = 0)).card ≤ n := (card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
            exact_mod_cast hnat
          have hsum1 : (∑ u' ∈ S.filter (fun u' => ¬ u' = 0),
              if u' = 0 then (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ)
              else (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) =
              ((S.filter (fun u' => ¬ u' = 0)).card : ℝ) *
                ((2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_congr rfl fun u' hu' => ite_eq_right (mem_filter.mp hu').2
          rw [hsum1]
          exact mul_le_mul_of_nonneg_right hc1
            (div_nonneg (mul_nonneg (by positivity) (avoid_positive y h).le) (by positivity))
        exact add_le_add h0_le hpos_le
      have hpart2 :
          (∑ _u' ∈ S,
            (𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) ≤
          ((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
        rw [sum_const, nsmul_eq_mul]
        have hScard : (S.card : ℝ) ≤ (n : ℝ) + 1 := by
          have hsub : S ⊆ range (n + 1) := fun u' hu' =>
            (mem_filter.mp (mem_filter.mp (mem_filter.mp hu').1).1).1
          exact_mod_cast (card_le_card hsub).trans_eq (card_range (n + 1))
        exact mul_le_mul_of_nonneg_right hScard (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      exact add_le_add hpart1 hpart2
    refine (sum_le_sum hinner).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hsum_nn : 0 ≤ (2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
        (n : ℝ) * ((2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2) +
        ((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by
      have ha0 := (avoid_positive y h).le
      have hrpow0 : 0 ≤ Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity
    refine (mul_le_mul_of_nonneg_right hV_card hsum_nn).trans ?_
    have hmain_part :
        (n : ℝ) * ((2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
          (n : ℝ) * ((2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2)) ≤
        (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
      have hκ43 : κ ^ 4 ≤ κ ^ 3 := by nlinarith [pow_nonneg hκ0.le 3]
      have hcoef : (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) / (y : ℝ)) +
          (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) ≤ (ε / 4) * κ ^ 2 := by
        have h1 : (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) / (y : ℝ)) ≤ 64 * κ ^ 4 := by
          calc
            (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) / (y : ℝ))
                ≤ (2 : ℝ) ^ 5 * κ ^ 5 * (2 / κ) := by gcongr
            _ = 64 * κ ^ 4 := by field_simp; ring
        have h2 : (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2) ≤ 128 * κ ^ 3 := by
          calc
            (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)
                ≤ (2 : ℝ) ^ 5 * κ ^ 5 * (4 / κ ^ 2) := by gcongr
            _ = 128 * κ ^ 3 := by field_simp; ring
        have h3 : 192 * κ ^ 3 ≤ (ε / 4) * κ ^ 2 := by
          have hk2 : 0 ≤ κ ^ 2 := by positivity
          nlinarith [hκ_ε]
        linarith
      calc
        (n : ℝ) * ((2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) +
          (n : ℝ) * ((2 : ℝ) ^ 5 * κ ^ 5 * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h / (y : ℝ) ^ 2))
            = ((2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) / (y : ℝ)) +
                (2 : ℝ) ^ 5 * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by ring
        _ ≤ ((ε / 4) * κ ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) :=
              mul_le_mul_of_nonneg_right hcoef (mul_nonneg (by positivity) (avoid_positive y h).le)
        _ ≤ ((ε / 4) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2)) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
    have hexp_part :
        (n : ℝ) * (((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))))) ≤
        (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
      have hav := avoid_lower_n hy1 hyn h
      have hexp := hN_exp n hn_exp
      have hcoef : ((n : ℝ) + (n : ℝ) ^ 2) *
          Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) ≤
          (ε / 4) * κ ^ 2 * OddGoldbach.avoid y h := by
        have h1 : ((n : ℝ) + (n : ℝ) ^ 2) *
            Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ))) ≤
            (ε / 4) * κ ^ 2 * ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ) ^ 2)]
          linarith [hexp]
        exact h1.trans (mul_le_mul_of_nonneg_left hav (by positivity))
      calc
        (n : ℝ) * (((n : ℝ) + 1) * ((𝓺 : ℝ) ^ n * Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))))
            = (𝓺 : ℝ) ^ n * (((n : ℝ) + (n : ℝ) ^ 2) *
                Real.rpow (𝓺 : ℝ) (-((1 / 20 : ℝ) * Real.rpow (n : ℝ) (1 / 10 : ℝ)))) := by ring
        _ ≤ (𝓺 : ℝ) ^ n * ((ε / 4) * κ ^ 2 * OddGoldbach.avoid y h) :=
              mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ ≤ (𝓺 : ℝ) ^ n * ((ε / 4) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
              have ha0 := (avoid_positive y h).le
              gcongr
        _ = (ε / 4) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
    linarith [hmain_part, hexp_part]
  linarith [hsplit, hnear_tot, hfar_tot]

end

end DswLeastPrime

end
