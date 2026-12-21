import Conjectures.Goldbach.DswCubic.Prop33BridgeCore
import Mathlib.Tactic

open scoped BigOperators Classical Polynomial
open Polynomial Finset Filter UniqueFactorizationMonoid
open DswCubicOT DswCubicOT.AsymmetricRough DswCubicOT.Mark
open DswCubicOT.Char3ClosureAssembly DswCubicOT.RoughDiscrepancy
open DswCubicOT.Char3ConcreteUnsigned DswCubicOT.Char3UnsignedClosure
open DswCubicOT.ExactIdentities
open Conjectures.Goldbach.DswCubic.ModelDecay
open OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet
open SuperPolyChar2.Part52JointBinBound

namespace Conjectures.Goldbach.DswCubic.Prop33Bridge

noncomputable section

/-! ## Section 3: Half-Triangle (`u ≤ v`) Cubic Single-Row Bound & Full Prop 3.3 Closure -/

private theorem invShift_admissible {F : Type} [Field F] {n : ℕ} {slope : Fˣ} {h : F[X]}
    (hh : h ∈ admissibleShift F n slope) :
    -C ((slope⁻¹ : Fˣ) : F) * h ∈ admissibleShift F n slope⁻¹ := by
  have hne : -((slope⁻¹ : Fˣ) : F) ≠ 0 := neg_ne_zero.mpr slope⁻¹.ne_zero
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 : C (-((slope⁻¹ : Fˣ) : F)) * h = 0 := by rw [C_neg]; exact h0
    rcases mul_eq_zero.mp h1 with hc | hh0
    · exact hne (C_eq_zero.mp hc)
    · exact hh.1 hh0
  · have heq : -C ((slope⁻¹ : Fˣ) : F) * h - C (1 - ((slope⁻¹ : Fˣ) : F)) * X ^ n =
        C (-((slope⁻¹ : Fˣ) : F)) * (h - C (1 - (slope : F)) * X ^ n) := by
      have hs : ((slope⁻¹ : Fˣ) : F) * (slope : F) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hC : C (-((slope⁻¹ : Fˣ) : F)) * C (1 - (slope : F)) = C (1 - ((slope⁻¹ : Fˣ) : F)) := by
        rw [← map_mul]; congr 1; linear_combination hs
      calc
        -C ((slope⁻¹ : Fˣ) : F) * h - C (1 - ((slope⁻¹ : Fˣ) : F)) * X ^ n
          = C (-((slope⁻¹ : Fˣ) : F)) * h - (C (-((slope⁻¹ : Fˣ) : F)) * C (1 - (slope : F))) * X ^ n := by
            rw [hC, C_neg]
        _ = C (-((slope⁻¹ : Fˣ) : F)) * (h - C (1 - (slope : F)) * X ^ n) := by ring
    rw [heq]
    have hV := hh.2
    simp only [DswCubicOT.V, Polynomial.mem_degreeLT] at hV ⊢
    exact (Polynomial.degree_mul_le _ _).trans_lt (by
      rw [Polynomial.degree_C hne, zero_add]; exact hV)

private theorem singularSeries_invShift {F : Type} [Field F] [Fintype F]
    (slope : Fˣ) (h : F[X]) :
    singularSeries F (-C ((slope⁻¹ : Fˣ) : F) * h) = singularSeries F h := by
  unfold singularSeries singularLocalFactor
  refine tprod_congr fun π => ?_
  have hdvd : π.1 ∣ (-C ((slope⁻¹ : Fˣ) : F) * h) ↔ π.1 ∣ h := by
    have hne : -((slope⁻¹ : Fˣ) : F) ≠ 0 := neg_ne_zero.mpr slope⁻¹.ne_zero
    have hu : IsUnit (C (-((slope⁻¹ : Fˣ) : F))) := Polynomial.isUnit_C.mpr hne.isUnit
    rw [show -C ((slope⁻¹ : Fˣ) : F) * h = C (-((slope⁻¹ : Fˣ) : F)) * h by rw [C_neg, neg_mul]]
    exact hu.dvd_mul_left
  simp [hdvd]

private theorem sliceSum_swap {F : Type} [Field F] [Fintype F]
    {n y : ℕ} {slope : Fˣ} {h : F[X]} (hh : h ∈ admissibleShift F n slope) (d₁ d₂ : ℕ) :
    sliceSum n y slope h d₁ d₂ =
      sliceSum n y slope⁻¹ (-C ((slope⁻¹ : Fˣ) : F) * h) d₂ d₁ := by
  unfold sliceSum
  let e := DswCubicOT.affineMonicEquiv F hh
  refine Fintype.sum_equiv e _ _ fun A => ?_
  have hY : (e A).1 = DswCubicOT.affine F slope h A.1 := rfl
  have hback : DswCubicOT.affine F slope⁻¹ (-C ((slope⁻¹ : Fˣ) : F) * h) (e A).1 = A.1 := by
    rw [hY]; unfold DswCubicOT.affine
    have hs : C ((slope⁻¹ : Fˣ) : F) * C (slope : F) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    calc
      C ((slope⁻¹ : Fˣ) : F) * (C (slope : F) * A.1 + h) + -C ((slope⁻¹ : Fˣ) : F) * h
        = (C ((slope⁻¹ : Fˣ) : F) * C (slope : F)) * A.1 := by ring
      _ = A.1 := by rw [hs, one_mul]
  dsimp only
  rw [hback, hY]
  have hiff :
      (A.1 ∈ DswCubicOT.Rough F n y ∧ DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
        Squarefree (A.1 * DswCubicOT.affine F slope h A.1)) ↔
      (DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧ A.1 ∈ DswCubicOT.Rough F n y ∧
        Squarefree (DswCubicOT.affine F slope h A.1 * A.1)) := by
    rw [mul_comm (DswCubicOT.affine F slope h A.1) A.1]; tauto
  by_cases hc : A.1 ∈ DswCubicOT.Rough F n y ∧ DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
      Squarefree (A.1 * DswCubicOT.affine F slope h A.1)
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), mul_comm]
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hiff.mpr h'))]

private theorem pairSum_ZRawType_eq_sum_sliceSum {F : Type} [Field F] [Fintype F]
    {n y : ℕ} (hn : 0 < n) (slope : Fˣ) {h : F[X]} (hh : h ∈ admissibleShift F n slope)
    (I J : Set ℝ) (f g : ℝ → ℝ) :
    pairSum n y y slope h
      (fun X Y => ZRawType n I f (factorDegreeType X) * ZRawType n J g (factorDegreeType Y)) =
      ∑ d₁ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ I),
        ∑ d₂ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ J),
          f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) * sliceSum n y slope h d₁ d₂ := by
  unfold pairSum sliceSum
  have hinner : ∀ (A : DswCubicOT.M F n),
      (if A.1 ∈ DswCubicOT.Rough F n y ∧ DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
          Squarefree (A.1 * DswCubicOT.affine F slope h A.1) then
        ZRawType n I f (factorDegreeType A.1) *
          ZRawType n J g (factorDegreeType (DswCubicOT.affine F slope h A.1))
      else 0) =
      ∑ d₁ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ I),
        ∑ d₂ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ J),
          f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) *
            (if A.1 ∈ DswCubicOT.Rough F n y ∧ DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
                Squarefree (A.1 * DswCubicOT.affine F slope h A.1) then
              (∑ D ∈ squarefreeMonicDivisors A.1,
                  if D.natDegree = d₁ then (-1 : ℝ) ^ (normalizedFactors (A.1 / D)).card else 0) *
              (∑ E ∈ squarefreeMonicDivisors (DswCubicOT.affine F slope h A.1),
                  if E.natDegree = d₂ then (-1 : ℝ) ^ (normalizedFactors (DswCubicOT.affine F slope h A.1 / E)).card else 0)
            else 0) := by
    intro A
    by_cases hr : A.1 ∈ DswCubicOT.Rough F n y ∧ DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
        Squarefree (A.1 * DswCubicOT.affine F slope h A.1)
    · rw [ite_eq_left hr]
      simp_rw [ite_eq_left hr]
      have hXsq : Squarefree A.1 := hr.2.2.squarefree_of_dvd (dvd_mul_right _ _)
      have hYsq : Squarefree (DswCubicOT.affine F slope h A.1) := hr.2.2.squarefree_of_dvd (dvd_mul_left _ _)
      have hYm := (DswCubicOT.affine_mem_M_iff F hh).mpr A.2
      rw [ZRawType_factorDegreeType_eq A.2.1 hXsq, ZRawType_factorDegreeType_eq hYm.1 hYsq]
      have hdeg_split : ∀ (Z : F[X]) (hZm : Z.Monic) (hZd : Z.natDegree = n) (hZsq : Squarefree Z)
          (S : Set ℝ) (w : ℝ → ℝ),
          (∑ D ∈ squarefreeMonicDivisors Z,
              if ((D.natDegree : ℝ) / (n : ℝ)) ∈ S then
                w ((D.natDegree : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (normalizedFactors (Z / D)).card
              else 0) =
          ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ S),
            w ((d : ℝ) / (n : ℝ)) *
              (∑ D ∈ squarefreeMonicDivisors Z,
                if D.natDegree = d then (-1 : ℝ) ^ (normalizedFactors (Z / D)).card else 0) := by
        intro Z hZm hZd hZsq S w
        have hstep :
            (∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ S),
              w ((d : ℝ) / (n : ℝ)) *
                (∑ D ∈ squarefreeMonicDivisors Z,
                  if D.natDegree = d then (-1 : ℝ) ^ (normalizedFactors (Z / D)).card else 0)) =
            ∑ D ∈ squarefreeMonicDivisors Z,
              ∑ d ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ S),
                if D.natDegree = d then w ((d : ℝ) / (n : ℝ)) * (-1 : ℝ) ^ (normalizedFactors (Z / D)).card else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs <;> ring
        rw [hstep]
        refine Finset.sum_congr rfl fun D hD => ?_
        have hD_le : D.natDegree ≤ n :=
          (Polynomial.natDegree_le_of_dvd ((mem_squarefreeMonicDivisors hZsq).mp hD).2 hZm.ne_zero).trans_eq hZd
        by_cases hS : ((D.natDegree : ℝ) / (n : ℝ)) ∈ S
        · rw [ite_eq_left hS, Finset.sum_eq_single D.natDegree]
          · simp
          · intro d _ hne; rw [ite_eq_right (Ne.symm hne)]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hS⟩) hnot
        · rw [ite_eq_right hS, Finset.sum_eq_zero]
          intro d hd
          have hne : D.natDegree ≠ d := fun heq => hS (heq ▸ (Finset.mem_filter.mp hd).2)
          rw [ite_eq_right hne]
      rw [hdeg_split A.1 A.2.1 A.2.2 hXsq I f, hdeg_split _ hYm.1 hYm.2 hYsq J g, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      ring
    · rw [ite_eq_right hr]
      simp_rw [ite_eq_right hr, mul_zero, Finset.sum_const_zero]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  rw [← Finset.mul_sum]

set_option maxHeartbeats 2000000 in
/-- Uniform vanishing of any `Q`-filtered half (`Q d₁ d₂ → d₂ ≤ d₁`) of `empiricalPairMeasure`
for bounded `ZRaw` marks in the cubic single-row region
`0 ≤ u, 0 ≤ v, δ ≤ 2 - 5 * max u v + min u v, δ ≤ 1 - u - v`. -/
private theorem cubic_half_empirical_vanish {F : Type} [Field F] [Fintype F] [CharP F 3]
    (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ)
    (Q : ℕ → ℕ → Prop) [DecidableRel Q] (hQ : ∀ d₁ d₂, Q d₁ d₂ → d₂ ≤ d₁)
    (hδ : 0 < δ)
    (hI : ∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ))
    (hJ : ∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ))
    (hf : ∀ t ∈ I, |f t| ≤ 1) (hg : ∀ t ∈ J, |g t| ≤ 1)
    (hM : ∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
      0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) :
    ∀ ε > 0, ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ᶠ n in atTop,
      ∀ (slope : Fˣ) (h : F[X]), h ∈ admissibleShift F n slope →
        (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F h) *
          |∑ d₁ ∈ (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ I),
            ∑ d₂ ∈ ((Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ J)).filter (fun d₂ => Q d₁ d₂),
              f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) *
                sliceSum n (roughCutoff κ n) slope h d₁ d₂| ≤ ε := by
  let _ : OddCarrier.Data 3 := DswLeastPrime.mkOddData3 F 3 (by decide)
  have hq3_nat : 3 ≤ Fintype.card F := char3_two_lt_card F
  have hq2 : 2 < Fintype.card F := by omega
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq3_nat
  have hqpos : 0 < q := by linarith
  have hS1_pos : 0 < singularSeries F 1 := singularSeries_pos F hq2 one_ne_zero
  let C_dens : ℝ := 3 * (Real.exp (2 * q)) ^ 2
  have hCdens_pos : 0 < C_dens := by positivity
  -- Invoke `DswCubicCartierWideRows` (`L = 6`) and `DswRoughEmptyMarkTwist` (`L = 4`)!
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨B_wide, hBwide_pos, k_wide, hkwide_pos, hwide_all⟩ :=
    Conjectures.Goldbach.DswCubicCartierWideRows F 3 rfl (δ : ℝ) hδR 6 (by decide)
  obtain ⟨B_emp, hBemp_pos, k_emp, hkemp_pos, hemp_all⟩ :=
    Conjectures.Goldbach.DswRoughEmptyMarkTwist F 3 (by decide) 4 (by decide)
  intro ε hε
  let κ_bound : ℝ := min (min (k_wide / 2) (k_emp / 2))
    (min (min (1 / 4) ((δ : ℝ) / 16))
      (min (Real.sqrt ((ε / 8) / (16 * B_wide * C_dens + 1)))
        (Real.sqrt ((ε / 8) / (B_emp * C_dens + 1)))))
  have hκb_pos : 0 < κ_bound := by
    have : 0 < k_wide / 2 := by positivity
    have : 0 < k_emp / 2 := by positivity
    have : 0 < (δ : ℝ) / 16 := by positivity
    have : 0 < Real.sqrt ((ε / 8) / (16 * B_wide * C_dens + 1)) := Real.sqrt_pos.mpr (by positivity)
    have : 0 < Real.sqrt ((ε / 8) / (B_emp * C_dens + 1)) := Real.sqrt_pos.mpr (by positivity)
    exact lt_min (lt_min ‹_› ‹_›) (lt_min (lt_min (by norm_num) ‹_›) (lt_min ‹_› ‹_›))
  refine ⟨κ_bound, hκb_pos, fun κ hκ0 hκle => ?_⟩
  have hκ_wide : κ < k_wide := by
    have h1 : κ ≤ k_wide / 2 := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hκ_emp : κ < k_emp := by
    have h1 : κ ≤ k_emp / 2 := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  have hκ_quarter : κ ≤ 1 / 4 := hκle.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hκ_δ16 : κ ≤ (δ : ℝ) / 16 := hκle.trans (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hκ_sqW : κ ^ 2 ≤ (ε / 8) / (16 * B_wide * C_dens + 1) := by
    have h1 : κ ≤ Real.sqrt ((ε / 8) / (16 * B_wide * C_dens + 1)) :=
      hκle.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
    calc
      κ ^ 2 ≤ (Real.sqrt ((ε / 8) / (16 * B_wide * C_dens + 1))) ^ 2 := pow_le_pow_left₀ hκ0.le h1 2
      _ = (ε / 8) / (16 * B_wide * C_dens + 1) := Real.sq_sqrt (by positivity)
  have hκ_sqE : κ ^ 2 ≤ (ε / 8) / (B_emp * C_dens + 1) := by
    have h1 : κ ≤ Real.sqrt ((ε / 8) / (B_emp * C_dens + 1)) :=
      hκle.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
    calc
      κ ^ 2 ≤ (Real.sqrt ((ε / 8) / (B_emp * C_dens + 1))) ^ 2 := pow_le_pow_left₀ hκ0.le h1 2
      _ = (ε / 8) / (B_emp * C_dens + 1) := Real.sq_sqrt (by positivity)
  obtain ⟨c_wide, hcwide_pos, N_wide, hN_wide⟩ := hwide_all κ hκ0 hκ_wide
  obtain ⟨N_emp, hN_emp⟩ := hemp_all κ hκ0 hκ_emp
  -- Tail thresholds as `n → ∞` (fixed `κ > 0`):
  -- (a) `q^{-(c_wide * n^{1/10})} * (n + 1)^4 / singularSeries F 1 ≤ ε / 8`
  have h_rpow_ev : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1) ^ 4 * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))) ≤
        (ε / 8) * singularSeries F 1 := by
    have h_lim : Filter.Tendsto (fun n : ℕ =>
        ((n : ℝ) + 1) ^ 4 * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))))
        atTop (nhds 0) := by
      -- Compare `q^{-(c n^{1/10})} ≤ exp(-c n^{1/10}) ≤ 50! / (c n^{1/10})^{50} = O(n^{-5})`!
      refine squeeze_zero_norm' (a := fun n : ℕ =>
          ((n : ℝ) + 1) ^ 4 * ((Nat.factorial 50 : ℝ) / (c_wide * (n : ℝ) ^ (1 / 10 : ℝ)) ^ 50)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hexp1 : Real.exp 1 ≤ q := Real.exp_one_lt_d9.le.trans (by linarith)
        set x : ℝ := c_wide * (n : ℝ) ^ (1 / 10 : ℝ)
        have hxpos : 0 < x := by positivity
        have hq_ge : Real.exp x ≤ q ^ x := by
          rw [show Real.exp x = (Real.exp 1) ^ x by rw [← Real.exp_mul, one_mul]]
          exact Real.rpow_le_rpow (Real.exp_pos 1).le hexp1 hxpos.le
        have h1 : q ^ (-x) ≤ Real.exp (-x) := by
          rw [Real.rpow_neg hqpos.le, Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos x) hq_ge
        have h2 : x ^ 50 / (Nat.factorial 50 : ℝ) ≤ Real.exp x :=
          Real.pow_div_factorial_le_exp x hxpos.le 50
        have h3 : Real.exp (-x) ≤ (Nat.factorial 50 : ℝ) / x ^ 50 := by
          rw [Real.exp_neg, le_div_iff₀ (pow_pos hxpos 50), inv_mul_le_iff₀ (Real.exp_pos x)]
          have hfac : (0 : ℝ) < Nat.factorial 50 := by positivity
          have := (div_le_iff₀ hfac).mp h2
          linarith
        exact h1.trans h3
      · have h_simpl : ∀ᶠ n : ℕ in atTop,
            ((n : ℝ) + 1) ^ 4 * ((Nat.factorial 50 : ℝ) / (c_wide * (n : ℝ) ^ (1 / 10 : ℝ)) ^ 50) ≤
              (16 * (Nat.factorial 50 : ℝ) / c_wide ^ 50) * ((n : ℝ)⁻¹) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
          have hr50 : ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 50 = (n : ℝ) ^ 5 := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 10 : ℝ)) 50, ← Real.rpow_mul hnpos.le]
            norm_num
          rw [mul_pow, hr50]
          have h4 : ((n : ℝ) + 1) ^ 4 ≤ 16 * (n : ℝ) ^ 4 := by
            have h2 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
            calc ((n : ℝ) + 1) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
              _ = 16 * (n : ℝ) ^ 4 := by ring
          calc
            ((n : ℝ) + 1) ^ 4 * ((Nat.factorial 50 : ℝ) / (c_wide ^ 50 * (n : ℝ) ^ 5))
              ≤ (16 * (n : ℝ) ^ 4) * ((Nat.factorial 50 : ℝ) / (c_wide ^ 50 * (n : ℝ) ^ 5)) :=
                mul_le_mul_of_nonneg_right h4 (by positivity)
            _ = (16 * (Nat.factorial 50 : ℝ) / c_wide ^ 50) * (n : ℝ)⁻¹ := by
                field_simp [hnpos.ne']
        refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) h_simpl ?_
        have hlim0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (16 * (Nat.factorial 50 : ℝ) / c_wide ^ 50)
        rw [mul_zero] at hlim0
        exact hlim0
    exact (h_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 8) * singularSeries F 1))).mono
      fun _ h => h.le
  -- (b) Squareful drop error: `(n + 1)^4 * 2^{2 / κ + 2} * q^{-y} / singularSeries F 1 ≤ ε / 8`
  have h_sq_ev : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 1) ^ 4 * ((2 ^ (n / (roughCutoff κ n + 1)) : ℝ) ^ 2 * (2 * q ^ (n - roughCutoff κ n))) /
        (q ^ n * singularSeries F 1) ≤ ε / 8 := by
    let Q_cap : ℕ := ⌊1 / κ⌋₊ + 1
    let C_sq : ℝ := (2 ^ Q_cap : ℝ) ^ 2 * 2 * q / singularSeries F 1
    have h_lim : Filter.Tendsto (fun n : ℕ => C_sq * ((n : ℝ) + 1) ^ 4 * q ^ (-(κ * (n : ℝ)))) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ =>
          C_sq * ((n : ℝ) + 1) ^ 4 * ((Nat.factorial 5 : ℝ) / (κ * (n : ℝ)) ^ 5)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hexp1 : Real.exp 1 ≤ q := Real.exp_one_lt_d9.le.trans (by linarith)
        set x : ℝ := κ * (n : ℝ)
        have hxpos : 0 < x := by positivity
        have hq_ge : Real.exp x ≤ q ^ x := by
          rw [show Real.exp x = (Real.exp 1) ^ x by rw [← Real.exp_mul, one_mul]]
          exact Real.rpow_le_rpow (Real.exp_pos 1).le hexp1 hxpos.le
        have h1 : q ^ (-x) ≤ Real.exp (-x) := by
          rw [Real.rpow_neg hqpos.le, Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos x) hq_ge
        have h2 : x ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp x :=
          Real.pow_div_factorial_le_exp x hxpos.le 5
        have h3 : Real.exp (-x) ≤ (Nat.factorial 5 : ℝ) / x ^ 5 := by
          rw [Real.exp_neg, le_div_iff₀ (pow_pos hxpos 5), inv_mul_le_iff₀ (Real.exp_pos x)]
          have hfac : (0 : ℝ) < Nat.factorial 5 := by positivity
          have := (div_le_iff₀ hfac).mp h2
          linarith
        exact h1.trans h3
      · have h_simpl : ∀ᶠ n : ℕ in atTop,
            C_sq * ((n : ℝ) + 1) ^ 4 * ((Nat.factorial 5 : ℝ) / (κ * (n : ℝ)) ^ 5) ≤
              (C_sq * 16 * (Nat.factorial 5 : ℝ) / κ ^ 5) * (n : ℝ)⁻¹ := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
          have h4 : ((n : ℝ) + 1) ^ 4 ≤ 16 * (n : ℝ) ^ 4 := by
            calc ((n : ℝ) + 1) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
              _ = 16 * (n : ℝ) ^ 4 := by ring
          rw [mul_pow]
          calc
            C_sq * ((n : ℝ) + 1) ^ 4 * ((Nat.factorial 5 : ℝ) / (κ ^ 5 * (n : ℝ) ^ 5))
              ≤ C_sq * (16 * (n : ℝ) ^ 4) * ((Nat.factorial 5 : ℝ) / (κ ^ 5 * (n : ℝ) ^ 5)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
            _ = (C_sq * 16 * (Nat.factorial 5 : ℝ) / κ ^ 5) * (n : ℝ)⁻¹ := by
                field_simp [hnpos.ne']
        refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) h_simpl ?_
        have hlim0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (C_sq * 16 * (Nat.factorial 5 : ℝ) / κ ^ 5)
        rw [mul_zero] at hlim0
        exact hlim0
    filter_upwards [h_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 8)),
      eventually_ge_atTop (⌈2 / κ⌉₊ + 2)] with n hln hn2
    have hnpos : 0 < n := by omega
    set y := roughCutoff κ n
    have hy_eq : y = ⌊κ * (n : ℝ)⌋₊ := roughCutoff_eq_floor (by linarith) hnpos
    have hyn : y ≤ n := by
      rw [hy_eq]; exact Nat.floor_le_of_le (by nlinarith)
    have hdiv_le : n / (y + 1) ≤ Q_cap := by
      have hy1 : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
      have h1 : ((n / (y + 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((y : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self n (y + 1)
      have h2 : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by
        rw [div_le_div_iff₀ (by positivity) hκ0, one_mul, mul_comm]; exact hy1.le
      have h3 : 1 / κ < (Q_cap : ℝ) := by
        dsimp only [Q_cap]; push_cast; exact Nat.lt_floor_add_one _
      exact_mod_cast (h1.trans h2).trans h3.le
    have h2pow : ((2 ^ (n / (y + 1)) : ℝ) ^ 2) ≤ (2 ^ Q_cap : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hdiv_le) 2
    have hq_ratio : q ^ (n - y) / q ^ n ≤ q * q ^ (-(κ * (n : ℝ))) := by
      have hcast : ((n - y : ℕ) : ℝ) = (n : ℝ) - (y : ℝ) := Nat.cast_sub hyn
      have hy_ge : κ * (n : ℝ) - 1 < (y : ℝ) := by rw [hy_eq]; exact Nat.sub_one_lt_floor _
      rw [← Real.rpow_natCast q (n - y), ← Real.rpow_natCast q n, ← Real.rpow_sub hqpos, hcast]
      have hsub : (n : ℝ) - (y : ℝ) - (n : ℝ) = -(y : ℝ) := by ring
      rw [hsub, show q * q ^ (-(κ * (n : ℝ))) = q ^ (1 + -(κ * (n : ℝ))) by
        rw [Real.rpow_add hqpos, Real.rpow_one]]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc
      ((n : ℝ) + 1) ^ 4 * ((2 ^ (n / (y + 1)) : ℝ) ^ 2 * (2 * q ^ (n - y))) / (q ^ n * singularSeries F 1)
        = ((n : ℝ) + 1) ^ 4 * ((2 ^ (n / (y + 1)) : ℝ) ^ 2 * 2 / singularSeries F 1) * (q ^ (n - y) / q ^ n) := by ring
      _ ≤ ((n : ℝ) + 1) ^ 4 * ((2 ^ Q_cap : ℝ) ^ 2 * 2 / singularSeries F 1) * (q * q ^ (-(κ * (n : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2pow (by norm_num)) hS1_pos.le) (by positivity))
            hq_ratio (by positivity) (by positivity)
      _ = C_sq * ((n : ℝ) + 1) ^ 4 * q ^ (-(κ * (n : ℝ))) := by dsimp only [C_sq]; ring
      _ ≤ ε / 8 := hln.le
  -- (c) Smallness condition for `roughDensity_le_const_mul_singularSeries`: `(16 + 2 / κ) / q^(y + 1) ≤ 1`
  have h_sm_ev : ∀ᶠ n : ℕ in atTop,
      (16 + 2 / κ) / q ^ (roughCutoff κ n + 1) ≤ 1 := by
    have h_lim : Filter.Tendsto (fun n : ℕ => (16 + 2 / κ) * q ^ (-(κ * (n : ℝ)))) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ => (16 + 2 / κ) * (1 / (κ * (n : ℝ)))) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hexp1 : Real.exp 1 ≤ q := Real.exp_one_lt_d9.le.trans (by linarith)
        set x : ℝ := κ * (n : ℝ)
        have hxpos : 0 < x := by positivity
        have hq_ge : Real.exp x ≤ q ^ x := by
          rw [show Real.exp x = (Real.exp 1) ^ x by rw [← Real.exp_mul, one_mul]]
          exact Real.rpow_le_rpow (Real.exp_pos 1).le hexp1 hxpos.le
        have h1 : q ^ (-x) ≤ Real.exp (-x) := by
          rw [Real.rpow_neg hqpos.le, Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos x) hq_ge
        have h2 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
        have h3 : Real.exp (-x) ≤ 1 / x := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ hxpos h2
        exact h1.trans h3
      · have h1 : (fun n : ℕ => (16 + 2 / κ) * (1 / (κ * (n : ℝ)))) =
            fun n : ℕ => ((16 + 2 / κ) / κ) * (n : ℝ)⁻¹ := by ext n; ring
        rw [h1]
        simpa [mul_zero] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((16 + 2 / κ) / κ)
    filter_upwards [h_lim.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with n hln hn1
    set y := roughCutoff κ n
    have hy_eq : y = ⌊κ * (n : ℝ)⌋₊ := roughCutoff_eq_floor (by linarith) (by omega)
    have hy1_ge : κ * (n : ℝ) ≤ ((y + 1 : ℕ) : ℝ) := by
      rw [hy_eq]; push_cast; exact (Nat.lt_floor_add_one _).le
    have hqpow : q ^ (κ * (n : ℝ)) ≤ q ^ (y + 1) := by
      rw [← Real.rpow_natCast q (y + 1)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hy1_ge
    calc
      (16 + 2 / κ) / q ^ (y + 1) = (16 + 2 / κ) * (q ^ (y + 1))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (16 + 2 / κ) * q ^ (-(κ * (n : ℝ))) := by
          rw [Real.rpow_neg hqpos.le]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hqpow) (by positivity)
      _ ≤ 1 := hln.le
  -- (d) Near-diagonal threshold: `16 * C_dens * (1 + rate 2 0) / (κ^4 * √n) ≤ ε / 8`
  let N_near : ℕ := ⌈(16 * C_dens * (1 + rate 2 0) / (κ ^ 4 * (ε / 8))) ^ 2⌉₊ + 1
  let N_lin : ℕ := max (max N_wide N_emp) (max N_near (max (⌈4 / κ ^ 2⌉₊ + 1) (max (⌈2 / κ⌉₊ + 2) (⌈12 / (δ : ℝ)⌉₊ + 10))))
  filter_upwards [h_rpow_ev, h_sq_ev, h_sm_ev, eventually_ge_atTop N_lin] with n hrpow_n hsq_n hsm_n hn
  have hn_wide : N_wide ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_emp : N_emp ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_near : N_near ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_k2 : ⌈4 / κ ^ 2⌉₊ + 1 ≤ n := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  have hn_k : ⌈2 / κ⌉₊ + 2 ≤ n := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
  have hn_δ : ⌈12 / (δ : ℝ)⌉₊ + 10 ≤ n := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hn
  have hnpos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  set y : ℕ := roughCutoff κ n
  have hy_eq : y = ⌊κ * (n : ℝ)⌋₊ := roughCutoff_eq_floor (by linarith) hnpos
  have hκn_ge2 : (2 : ℝ) ≤ κ * (n : ℝ) := by
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈2 / κ⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega)
    have h3 : 2 / κ ≤ (n : ℝ) := hc.trans hle
    rwa [div_le_iff₀ hκ0, mul_comm] at h3
  have hy1 : 1 ≤ y := by rw [hy_eq]; exact Nat.le_floor (by push_cast; linarith)
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy1
  have hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := by
    have hlt : κ * (n : ℝ) - 1 < (y : ℝ) := by rw [hy_eq]; exact Nat.sub_one_lt_floor _
    linarith
  have hy_le_κn : (y : ℝ) ≤ κ * (n : ℝ) := by rw [hy_eq]; exact Nat.floor_le (by positivity)
  have hy_sq_ge : n ≤ y ^ 2 := by
    have hc : 4 / κ ^ 2 ≤ (⌈4 / κ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hle : (⌈4 / κ ^ 2⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌈4 / κ ^ 2⌉₊ ≤ n by omega)
    have h4 : (4 : ℝ) ≤ κ ^ 2 * (n : ℝ) := by
      have := hc.trans hle
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    have h1 : (n : ℝ) ≤ ((κ / 2) * (n : ℝ)) ^ 2 := by nlinarith
    exact_mod_cast h1.trans (pow_le_pow_left₀ (by positivity) hy_half 2)
  have hny_le : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by
    rw [div_le_div_iff₀ hy_pos hκ0]; linarith
  have hny1_le : (n : ℝ) / ((y : ℝ) + 1) ≤ 1 / κ := by
    have hlt : κ * (n : ℝ) < (y : ℝ) + 1 := by rw [hy_eq]; exact Nat.lt_floor_add_one _
    rw [div_le_div_iff₀ (by positivity) hκ0, one_mul, mul_comm]; exact hlt.le
  intro slope h hh
  have hSh_pos : 0 < singularSeries F h := singularSeries_pos F hq2 hh.1
  have hS1_le : singularSeries F 1 ≤ singularSeries F h := singularSeries_one_le F hq2 hh.1
  have hdens_bd := roughDensity_le_const_mul_singularSeries hq3_nat hκ0 (by linarith) hnpos hh hsm_n
  have hdens_nn : 0 ≤ roughDensity F y h := by
    rw [← oddAvoid_eq_roughDensity F y h]
    exact (OddGoldbach.avoid_positive y h).le
  have hh_dswV : h - C (1 - (slope : F)) * X ^ n ∈
      (Finset.univ : Finset (Fin n → F)).image
        (fun a => ∑ i : Fin n, Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val) :=
    mem_dswV_iff_V.mpr hh.2
  let D1 := (Finset.range (n + 1)).filter fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ I
  let D2 := (Finset.range (n + 1)).filter fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ J
  -- Bound each `(d₁, d₂)` slice with `d₂ ≤ d₁` in the 3 regimes: `(0, 0)`, near `(d₁ - d₂)^2 < n`, far `n ≤ (d₁ - d₂)^2`!
  have h00_bd : |sliceSum n y slope h 0 0| ≤ B_emp * κ ^ 4 * q ^ n * roughDensity F y h := by
    have hemp_call := hN_emp n hn_emp (slope : F) slope.ne_zero h hh.1 hh_dswV
      (fun _ => (1 : ℂ)) (fun _ _ => by simp) (fun _ _ _ _ => by simp)
    dsimp only at hemp_call
    rw [← hy_eq, dswDensity_eq_roughDensity] at hemp_call
    have hEq00 : (sliceSum n y slope h 0 0 : ℂ) =
        ∑ x ∈ (Finset.univ : Finset (Fin n → F)).image
            (fun a => ∑ i : Fin n, Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val),
          let X := Polynomial.X ^ n + x
          let Y := Polynomial.C (slope : F) * X + h
          if Squarefree (X * Y) ∧
              ∀ P ∈ ((Finset.range (y + 1)).biUnion (fun k =>
                ((Finset.univ : Finset (Fin k → F)).image
                  (fun a => ∑ i : Fin k, Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val)).image
                  (fun z => (Polynomial.X : Polynomial F) ^ k + z))), Irreducible P → ¬ P ∣ X * Y
          then ((-1 : ℂ) ^ (normalizedFactors X).card) * ((-1 : ℂ) ^ (normalizedFactors Y).card) * 1
          else 0 := by
      unfold sliceSum
      rw [Complex.ofReal_sum]
      refine Finset.sum_bij (fun (A : DswCubicOT.M F n) _ => A.1 - Polynomial.X ^ n)
        (fun A _ => mem_dswV_iff_V.mpr ((DswCubicOT.mem_M_iff_sub_X_pow_mem_V F).mp A.2))
        (fun A₁ _ A₂ _ heq => Subtype.ext (by linear_combination heq))
        (fun x hx => ⟨⟨Polynomial.X ^ n + x, (DswCubicOT.mem_M_iff_sub_X_pow_mem_V F).mpr (by simpa using mem_dswV_iff_V.mp hx)⟩,
          Finset.mem_univ _, by ring⟩)
        (fun A _ => ?_)
      have hX_eq : Polynomial.X ^ n + (A.1 - Polynomial.X ^ n) = A.1 := by ring
      dsimp only
      rw [hX_eq]
      have hrough_eq :
          (A.1 ∈ DswCubicOT.Rough F n y ∧
            DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
            Squarefree (A.1 * DswCubicOT.affine F slope h A.1)) ↔
          (Squarefree (A.1 * (C (slope : F) * A.1 + h)) ∧
            ∀ P ∈ ((Finset.range (y + 1)).biUnion (fun k =>
              ((Finset.univ : Finset (Fin k → F)).image
                (fun a => ∑ i : Fin k, Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val)).image
                (fun z => (Polynomial.X : Polynomial F) ^ k + z))),
              Irreducible P → ¬ P ∣ A.1 * (C (slope : F) * A.1 + h)) := by
        have hYm := (DswCubicOT.affine_mem_M_iff F hh).mpr A.2
        constructor
        · rintro ⟨hXr, hYr, hsq⟩
          refine ⟨hsq, fun P hPu hPi hdvd => ?_⟩
          obtain ⟨hPm, hPd⟩ := mem_dswUpto_iff.mp hPu
          rcases hPi.prime.dvd_mul.mp hdvd with hPX | hPY
          · exact not_lt.mpr hPd (hXr.2.2 P ⟨hPm, hPi⟩ hPX)
          · exact not_lt.mpr hPd (hYr.2.2 P ⟨hPm, hPi⟩ hPY)
        · rintro ⟨hsq, hav⟩
          refine ⟨⟨A.2, hsq.squarefree_of_dvd (dvd_mul_right _ _),
            fun P ⟨hPm, hPi⟩ hPX => lt_of_not_ge fun hPd =>
              hav P (mem_dswUpto_iff.mpr ⟨hPm, hPd⟩) hPi (dvd_mul_of_dvd_left hPX _)⟩,
            ⟨hYm, hsq.squarefree_of_dvd (dvd_mul_left _ _),
              fun P ⟨hPm, hPi⟩ hPY => lt_of_not_ge fun hPd =>
                hav P (mem_dswUpto_iff.mpr ⟨hPm, hPd⟩) hPi (dvd_mul_of_dvd_right hPY _)⟩,
            hsq⟩
      by_cases hr : A.1 ∈ DswCubicOT.Rough F n y ∧
          DswCubicOT.affine F slope h A.1 ∈ DswCubicOT.Rough F n y ∧
          Squarefree (A.1 * DswCubicOT.affine F slope h A.1)
      · rw [ite_eq_left hr, ite_eq_left (hrough_eq.mp hr), mul_one]
        have hXsq : Squarefree A.1 := hr.2.2.squarefree_of_dvd (dvd_mul_right _ _)
        have hYsq : Squarefree (DswCubicOT.affine F slope h A.1) := hr.2.2.squarefree_of_dvd (dvd_mul_left _ _)
        have hdeg0 : ∀ (Z : F[X]), Squarefree Z →
            (∑ D ∈ squarefreeMonicDivisors Z, if D.natDegree = 0 then (-1 : ℝ) ^ (normalizedFactors (Z / D)).card else 0) =
            (-1 : ℝ) ^ (normalizedFactors Z).card := fun Z hZsq => by
          rw [Finset.sum_eq_single (1 : F[X])]
          · simp
          · intro D hD hD1
            have hDm := ((mem_squarefreeMonicDivisors hZsq).mp hD).1
            have hne0 : D.natDegree ≠ 0 := fun hz => hD1 (Polynomial.eq_one_of_monic_natDegree_zero hDm hz)
            rw [ite_eq_right hne0]
          · intro h1
            exact absurd ((mem_squarefreeMonicDivisors hZsq).mpr ⟨Polynomial.monic_one, one_dvd Z⟩) h1
        rw [hdeg0 A.1 hXsq, hdeg0 _ hYsq]
        change (((-1 : ℝ) ^ (normalizedFactors A.1).card * (-1 : ℝ) ^ (normalizedFactors (C (slope : F) * A.1 + h)).card : ℝ) : ℂ) = _
        push_cast; rfl
      · rw [ite_eq_right hr, ite_eq_right (fun h' => hr (hrough_eq.mpr h')), Complex.ofReal_zero]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hEq00]
    exact hemp_call
  -- Now bound the general `(d₁, d₂)` slice (`d₂ ≤ d₁`, `(d₁, d₂) ≠ (0, 0)`)!
  let E_sq : ℝ := (2 ^ (n / (y + 1)) : ℝ) ^ 2 * (2 * q ^ (n - y))
  have hslice_near : ∀ d₁ ∈ D1, ∀ d₂ ∈ D2, d₂ ≤ d₁ → ¬ n ≤ (d₁ - d₂) ^ 2 → (d₁ = 0 ∧ d₂ = 0 → False) →
      |sliceSum n y slope h d₁ d₂| ≤
        E_sq + (1 + rate 2 0) * q ^ n * roughDensity F y h / (y : ℝ) ^ 2 := by
    intro d₁ hd₁ d₂ hd₂ hd21 hnotfar hnz
    have hd₁I := (Finset.mem_filter.mp hd₁).2
    have hd₂J := (Finset.mem_filter.mp hd₂).2
    have hRat_u : uLo ≤ (d₁ : ℚ) / (n : ℚ) ∧ (d₁ : ℚ) / (n : ℚ) ≤ uHi :=
      ⟨by rw [← Rat.cast_le (K := ℝ)]; push_cast; exact (hI _ hd₁I).1, by rw [← Rat.cast_le (K := ℝ)]; push_cast; exact (hI _ hd₁I).2⟩
    have hRat_v : vLo ≤ (d₂ : ℚ) / (n : ℚ) ∧ (d₂ : ℚ) / (n : ℚ) ≤ vHi :=
      ⟨by rw [← Rat.cast_le (K := ℝ)]; push_cast; exact (hJ _ hd₂J).1, by rw [← Rat.cast_le (K := ℝ)]; push_cast; exact (hJ _ hd₂J).2⟩
    obtain ⟨_, _, _, h1uvQ⟩ := hM _ _ hRat_u.1 hRat_u.2 hRat_v.1 hRat_v.2
    have hδn_le : (δ : ℝ) * (n : ℝ) ≤ (n : ℝ) - (d₁ : ℝ) - (d₂ : ℝ) := by
      have h1 : (δ : ℝ) ≤ 1 - (d₁ : ℝ) / (n : ℝ) - (d₂ : ℝ) / (n : ℝ) := by have hq := (Rat.cast_le (K := ℝ)).mpr h1uvQ; push_cast at hq; exact hq
      have h2 := mul_le_mul_of_nonneg_right h1 hnR_pos.le
      have h3 : (1 - (d₁ : ℝ) / (n : ℝ) - (d₂ : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) - (d₁ : ℝ) - (d₂ : ℝ) := by field_simp
      linarith
    have huv_le : d₂ + d₁ ≤ n := by
      have : ((d₂ + d₁ : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith [mul_pos hδR hnR_pos]
      exact_mod_cast this
    let R := (Slice.marks y d₁ h ×ˢ Slice.marks y d₂ h).filter
      fun r => IsCoprime r.1 r.2 ∧ (DswLeastPrime.originA (slope : F) h r.1 r.2 (n - d₁) (n - d₂)).Nonempty
    have hch : ∀ r : F[X] × F[X], ∃ p1 p2 : F[X],
        r ∈ R → (p1, p2) ∈ DswLeastPrime.originA (slope : F) h r.1 r.2 (n - d₁) (n - d₂) := fun r => by
      by_cases hr : r ∈ R
      · obtain ⟨⟨p1, p2⟩, hp⟩ := (Finset.mem_filter.mp hr).2.2; exact ⟨p1, p2, fun _ => hp⟩
      · exact ⟨0, 0, fun hm => (hr hm).elim⟩
    choose A₀ C₀ hAC using hch
    have hdiff := sliceSum_sub_wideSum_le F hh huv_le A₀ C₀ hAC
    -- If `d₁ ≤ y`, then since `d₁ > 0`, `marks y d₁ h = ∅`, so `R = ∅`!
    by_cases hRempty : R = ∅
    · change |sliceSum n y slope h d₁ d₂ - ∑ r ∈ R, _| ≤ _ at hdiff
      rw [hRempty, Finset.sum_empty, sub_zero] at hdiff
      exact hdiff.trans (le_add_of_nonneg_right (by have := (positive_rate 0).le; positivity))
    · obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hRempty
      have hd1_gt_y : y < d₁ := by
        have hd1_pos : 0 < d₁ := by
          by_contra h0
          exact hnz ⟨by omega, by omega⟩
        have hD0 := (Finset.mem_product.mp (Finset.mem_filter.mp hr₀).1).1
        have hD0m := Slice.marks_monic hD0
        have hD0r := Slice.marks_rough hD0
        by_contra hle
        have hne1 : r₀.1 ≠ 1 := fun h1 => by have hd := hD0m.2; rw [h1, Polynomial.natDegree_one] at hd; omega
        have hnu : ¬ IsUnit r₀.1 := fun hu => hne1 (Polynomial.eq_one_of_monic_natDegree_zero hD0m.1 (Polynomial.natDegree_eq_zero_of_isUnit hu))
        obtain ⟨p0, hp0_ir, hp0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hD0m.1.ne_zero
        let P := normalize p0
        have hPm : P.Monic := Polynomial.monic_normalize hp0_ir.ne_zero
        have hPi : Irreducible P := (associated_normalize p0).irreducible hp0_ir
        have hPdvd : P ∣ r₀.1 := (associated_normalize p0).dvd_iff_dvd_left.mp hp0_dvd
        have hPdeg : P.natDegree ≤ y := (Polynomial.natDegree_le_of_dvd hPdvd hD0m.1.ne_zero).trans (by rw [hD0m.2]; omega)
        exact hD0r P (OddGoldbach.mem_primeSet.mpr ⟨hPm, hPi, hPdeg⟩) hPdvd
      have hd2_pos : 0 < d₂ := by
        by_contra h0
        have h20 : d₂ = 0 := by omega
        apply hnotfar; rw [h20, Nat.sub_zero]
        exact hy_sq_ge.trans (Nat.pow_le_pow_left hd1_gt_y.le 2)
      have hm_sift : 3 + 8 * y ≤ n - d₂ - d₁ := by
        have h12 : (12 : ℝ) ≤ (δ : ℝ) * (n : ℝ) := by
          have hc : 12 / (δ : ℝ) ≤ (⌈12 / (δ : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
          have hle : (⌈12 / (δ : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌈12 / (δ : ℝ)⌉₊ ≤ n by omega)
          have := hc.trans hle
          rwa [div_le_iff₀ hδR, mul_comm] at this
        have hcast : ((n - d₂ - d₁ : ℕ) : ℝ) = (n : ℝ) - (d₁ : ℝ) - (d₂ : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
        have : ((3 + 8 * y : ℕ) : ℝ) ≤ ((n - d₂ - d₁ : ℕ) : ℝ) := by
          push_cast; rw [hcast]; nlinarith
        exact_mod_cast this
      have hwide_bd :
          |∑ r ∈ R, ∑ x ∈ OddGoldbach.vectors (n - d₂ - d₁),
            let A := A₀ r + r.2 * x
            let C_val := C₀ r + C (slope : F) * r.1 * x
            if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
              (-1 : ℝ) ^ (normalizedFactors A).card * (-1 : ℝ) ^ (normalizedFactors C_val).card
            else 0| ≤
          (1 + rate 2 0) * q ^ n * roughDensity F y h / (y : ℝ) ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ r ∈ R,
            |∑ x ∈ OddGoldbach.vectors (n - d₂ - d₁),
              let A := A₀ r + r.2 * x
              let C_val := C₀ r + C (slope : F) * r.1 * x
              if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
                (-1 : ℝ) ^ (normalizedFactors A).card * (-1 : ℝ) ^ (normalizedFactors C_val).card
              else 0| ≤
            q ^ (n - d₂ - d₁) * roughDensity F y h * (1 + rate 2 0) := by
          intro r hr
          obtain ⟨hr_prod, _, _⟩ := Finset.mem_filter.mp hr
          obtain ⟨hDm, hEm⟩ := Finset.mem_product.mp hr_prod
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hpt : ∀ x ∈ OddGoldbach.vectors (n - d₂ - d₁),
              |let A := A₀ r + r.2 * x
               let C_val := C₀ r + C (slope : F) * r.1 * x
               if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
                 (-1 : ℝ) ^ (normalizedFactors A).card * (-1 : ℝ) ^ (normalizedFactors C_val).card
               else 0| ≤
              if OddGoldbach.rough y (A₀ r + r.2 * x) ∧ OddGoldbach.rough y (C₀ r + C (slope : F) * r.1 * x)
              then (1 : ℝ) else 0 := fun x _ => by
            dsimp only
            by_cases h1 : Squarefree ((A₀ r + r.2 * x) * (C₀ r + C (slope : F) * r.1 * x)) ∧
                OddGoldbach.rough y ((A₀ r + r.2 * x) * (C₀ r + C (slope : F) * r.1 * x))
            · rw [ite_eq_left h1, ite_eq_left (OddGoldbach.rough_mul.mp h1.2)]
              simp [abs_mul]
            · rw [ite_eq_right h1, abs_zero]
              split_ifs <;> norm_num
          refine (Finset.sum_le_sum hpt).trans ?_
          rw [Finset.sum_boole]
          exact near_rough_card_le F slope.ne_zero hy1 hm_sift (Finset.mem_filter.mp (hAC r hr)).2
            (Slice.marks_rough hDm) (Slice.marks_rough hEm)
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hRcard : (R.card : ℝ) ≤ q ^ (d₁ + d₂) / (y : ℝ) ^ 2 := by
          have hsub : R ⊆ Slice.marks y d₁ h ×ˢ Slice.marks y d₂ h := Finset.filter_subset _ _
          have hnat : R.card ≤ (Slice.marks y d₁ h).card * (Slice.marks y d₂ h).card :=
            (Finset.card_le_card hsub).trans_eq (Finset.card_product _ _)
          have h1 := Slice.marks_size h (by omega : 0 < y) (by omega : 0 < d₁)
          have h2 := Slice.marks_size h (by omega : 0 < y) hd2_pos
          calc
            (R.card : ℝ) ≤ ((Slice.marks y d₁ h).card : ℝ) * ((Slice.marks y d₂ h).card : ℝ) := by exact_mod_cast hnat
            _ ≤ (q ^ d₁ / (y : ℝ)) * (q ^ d₂ / (y : ℝ)) := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
            _ = q ^ (d₁ + d₂) / (y : ℝ) ^ 2 := by rw [pow_add]; ring
        have hpow : q ^ (d₁ + d₂) * q ^ (n - d₂ - d₁) = q ^ n := by
          rw [← pow_add, show d₁ + d₂ + (n - d₂ - d₁) = n by omega]
        calc
          (R.card : ℝ) * (q ^ (n - d₂ - d₁) * roughDensity F y h * (1 + rate 2 0))
            ≤ (q ^ (d₁ + d₂) / (y : ℝ) ^ 2) * (q ^ (n - d₂ - d₁) * roughDensity F y h * (1 + rate 2 0)) :=
              mul_le_mul_of_nonneg_right hRcard (mul_nonneg (mul_nonneg (by positivity) hdens_nn) (add_nonneg zero_le_one (positive_rate 0).le))
          _ = (1 + rate 2 0) * (q ^ (d₁ + d₂) * q ^ (n - d₂ - d₁)) * roughDensity F y h / (y : ℝ) ^ 2 := by ring
          _ = (1 + rate 2 0) * q ^ n * roughDensity F y h / (y : ℝ) ^ 2 := by rw [hpow]
      have habs := abs_sub_le (sliceSum n y slope h d₁ d₂)
        (∑ r ∈ R, ∑ x ∈ OddGoldbach.vectors (n - d₂ - d₁),
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C (slope : F) * r.1 * x
          if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
            (-1 : ℝ) ^ (normalizedFactors A).card * (-1 : ℝ) ^ (normalizedFactors C_val).card
          else 0) 0
      simp only [sub_zero] at habs
      linarith
  have hslice_far : ∀ d₁ ∈ D1, ∀ d₂ ∈ D2, d₂ ≤ d₁ → n ≤ (d₁ - d₂) ^ 2 →
      |sliceSum n y slope h d₁ d₂| ≤
        E_sq +
        (if d₂ = 0 then B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ)
         else B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) ^ 2) +
        q ^ n * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))) := by
    intro d₁ hd₁ d₂ hd₂ hd21 hfar
    have hd₁I := (Finset.mem_filter.mp hd₁).2
    have hd₂J := (Finset.mem_filter.mp hd₂).2
    have hRat_u : uLo ≤ (d₁ : ℚ) / (n : ℚ) ∧ (d₁ : ℚ) / (n : ℚ) ≤ uHi :=
      ⟨by rw [← Rat.cast_le (K := ℝ)]; push_cast; exact (hI _ hd₁I).1, by rw [← Rat.cast_le (K := ℝ)]; push_cast; exact (hI _ hd₁I).2⟩
    have hRat_v : vLo ≤ (d₂ : ℚ) / (n : ℚ) ∧ (d₂ : ℚ) / (n : ℚ) ≤ vHi :=
      ⟨by rw [← Rat.cast_le (K := ℝ)]; push_cast; exact (hJ _ hd₂J).1, by rw [← Rat.cast_le (K := ℝ)]; push_cast; exact (hJ _ hd₂J).2⟩
    obtain ⟨_, _, h5Q, h1uvQ⟩ := hM _ _ hRat_u.1 hRat_u.2 hRat_v.1 hRat_v.2
    have hmaxQ : max ((d₁ : ℚ) / (n : ℚ)) ((d₂ : ℚ) / (n : ℚ)) = (d₁ : ℚ) / (n : ℚ) :=
      max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hd21) (Nat.cast_nonneg n))
    have hminQ : min ((d₁ : ℚ) / (n : ℚ)) ((d₂ : ℚ) / (n : ℚ)) = (d₂ : ℚ) / (n : ℚ) :=
      min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hd21) (Nat.cast_nonneg n))
    rw [hmaxQ, hminQ] at h5Q
    have h5R : 5 * (d₁ : ℝ) + (δ : ℝ) * (n : ℝ) ≤ 2 * (n : ℝ) + (d₂ : ℝ) := by
      have h1 : (δ : ℝ) ≤ 2 - 5 * ((d₁ : ℝ) / (n : ℝ)) + (d₂ : ℝ) / (n : ℝ) := by have hq := (Rat.cast_le (K := ℝ)).mpr h5Q; push_cast at hq; exact hq
      have h2 := mul_le_mul_of_nonneg_right h1 hnR_pos.le
      have h3 : (2 - 5 * ((d₁ : ℝ) / (n : ℝ)) + (d₂ : ℝ) / (n : ℝ)) * (n : ℝ) =
          2 * (n : ℝ) - 5 * (d₁ : ℝ) + (d₂ : ℝ) := by field_simp
      linarith
    have h1uvR : (δ : ℝ) * (n : ℝ) ≤ (n : ℝ) - (d₁ : ℝ) - (d₂ : ℝ) := by
      have h1 : (δ : ℝ) ≤ 1 - (d₁ : ℝ) / (n : ℝ) - (d₂ : ℝ) / (n : ℝ) := by have hq := (Rat.cast_le (K := ℝ)).mpr h1uvQ; push_cast at hq; exact hq
      have h2 := mul_le_mul_of_nonneg_right h1 hnR_pos.le
      have h3 : (1 - (d₁ : ℝ) / (n : ℝ) - (d₂ : ℝ) / (n : ℝ)) * (n : ℝ) =
          (n : ℝ) - (d₁ : ℝ) - (d₂ : ℝ) := by field_simp
      linarith
    have huv_le : d₂ + d₁ ≤ n := by
      have : ((d₂ + d₁ : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith [mul_pos hδR hnR_pos]
      exact_mod_cast this
    have h2v : 2 * d₁ ≤ n := by
      have : (2 * (d₁ : ℝ)) ≤ (n : ℝ) := by
        have hd21R : (d₂ : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd21
        linarith [mul_pos hδR hnR_pos]
      exact_mod_cast this
    have hm_δ : (δ : ℝ) * (n : ℝ) ≤ ((n - d₂ - d₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; linarith
    have hd1_pos : 0 < d₁ := by
      by_contra h0; have : d₁ = 0 := by omega
      have : d₂ = 0 := by omega
      simp [‹d₁ = 0›, ‹d₂ = 0›] at hfar; omega
    let R := (Slice.marks y d₁ h ×ˢ Slice.marks y d₂ h).filter
      fun r => IsCoprime r.1 r.2 ∧ (DswLeastPrime.originA (slope : F) h r.1 r.2 (n - d₁) (n - d₂)).Nonempty
    have hch : ∀ r : F[X] × F[X], ∃ p1 p2 : F[X],
        r ∈ R → (p1, p2) ∈ DswLeastPrime.originA (slope : F) h r.1 r.2 (n - d₁) (n - d₂) := fun r => by
      by_cases hr : r ∈ R
      · obtain ⟨⟨p1, p2⟩, hp⟩ := (Finset.mem_filter.mp hr).2.2; exact ⟨p1, p2, fun _ => hp⟩
      · exact ⟨0, 0, fun hm => (hr hm).elim⟩
    choose A₀ C₀ hAC using hch
    have hdiff := sliceSum_sub_wideSum_le F hh huv_le A₀ C₀ hAC
    -- Invoke `hN_wide` (`Conjectures.Goldbach.DswCubicCartierWideRows`)!
    have hR_hyp : ∀ r ∈ R,
        r.1 ∈ ((Finset.univ : Finset (Fin d₁ → F)).image
          (fun a => ∑ i : Fin d₁, Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val)).image
          (fun x => (Polynomial.X : Polynomial F) ^ d₁ + x) ∧
        r.2 ∈ ((Finset.univ : Finset (Fin d₂ → F)).image
          (fun a => ∑ i : Fin d₂, Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val)).image
          (fun x => (Polynomial.X : Polynomial F) ^ d₂ + x) ∧
        (Squarefree (r.1 * r.2) ∧
          ∀ P ∈ (Finset.range (⌊κ * (n : ℝ)⌋₊ + 1)).biUnion (fun k =>
            ((Finset.univ : Finset (Fin k → F)).image
              (fun a => ∑ i : Fin k, Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val)).image
              (fun x => (Polynomial.X : Polynomial F) ^ k + x)),
            Irreducible P → ¬ P ∣ r.1 * r.2) ∧
        IsCoprime (r.1 * r.2) h := by
      intro r hr
      obtain ⟨hr_prod, hcop, _⟩ := Finset.mem_filter.mp hr
      obtain ⟨hD, hE⟩ := Finset.mem_product.mp hr_prod
      have hDm := Slice.marks_monic hD
      have hEm := Slice.marks_monic hE
      have hDms := OddGoldbach.Pattern.Degree.mem_modelSet.mp (Finset.mem_filter.mp hD).1
      have hEms := OddGoldbach.Pattern.Degree.mem_modelSet.mp (Finset.mem_filter.mp hE).1
      have hDsq : Squarefree r.1 := (squarefree_iff_nodup_normalizedFactors hDm.1.ne_zero).mpr hDms.2.2.2
      have hEsq : Squarefree r.2 := (squarefree_iff_nodup_normalizedFactors hEm.1.ne_zero).mpr hEms.2.2.2
      refine ⟨mem_dswM_iff_M.mpr hDm, mem_dswM_iff_M.mpr hEm,
        ⟨squarefree_mul_of_coprime_aux hDsq hEsq hcop, fun P hPu hPi hdvd => ?_⟩,
        (Finset.mem_filter.mp hD).2.mul_left (Finset.mem_filter.mp hE).2⟩
      obtain ⟨hPm, hPd⟩ := mem_dswUpto_iff.mp hPu
      rw [← hy_eq] at hPd
      exact ((Slice.marks_rough hD).mul (Slice.marks_rough hE))
        P (OddGoldbach.mem_primeSet.mpr ⟨hPm, hPi, hPd⟩) hdvd
    have hAC_hyp : ∀ r ∈ R,
        A₀ r ∈ ((Finset.univ : Finset (Fin (n - d₁) → F)).image
          (fun a => ∑ i : Fin (n - d₁), Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val)).image
          (fun x => (Polynomial.X : Polynomial F) ^ (n - d₁) + x) ∧
        C₀ r ∈ ((Finset.univ : Finset (Fin (n - d₂) → F)).image
          (fun a => ∑ i : Fin (n - d₂), Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val)).image
          (fun x => (Polynomial.X : Polynomial F) ^ (n - d₂) + x) ∧
        r.2 * C₀ r = C (slope : F) * r.1 * A₀ r + h := by
      intro r hr
      obtain ⟨hm, he⟩ := Finset.mem_filter.mp (hAC r hr)
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hm
      exact ⟨mem_dswM_iff_M.mpr (OddGoldbach.mem_monics.mp h1),
             mem_dswM_iff_M.mpr (OddGoldbach.mem_monics.mp h2), he⟩
    have hwide_call := hN_wide n hn_wide (slope : F) slope.ne_zero h hh.1 hh_dswV
      d₂ d₁ hd21 h2v hfar hm_δ h5R R hR_hyp A₀ C₀ hAC_hyp
      (fun A _ => (-1 : ℂ) ^ (normalizedFactors A).card) (fun A _ => by simp)
      (fun _ _ => (1 : ℂ)) (fun _ _ => ⟨fun _ _ => by simp, fun _ _ _ _ => by simp⟩)
    dsimp only at hwide_call
    rw [← hy_eq, dswDensity_eq_roughDensity] at hwide_call
    -- Match our `wideSum` inner sum with `hwide_call`!
    have hwide_le :
        |∑ r ∈ R, ∑ x ∈ OddGoldbach.vectors (n - d₂ - d₁),
          let A := A₀ r + r.2 * x
          let C_val := C₀ r + C (slope : F) * r.1 * x
          if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
            (-1 : ℝ) ^ (normalizedFactors A).card * (-1 : ℝ) ^ (normalizedFactors C_val).card
          else 0| ≤
        B_wide * κ ^ 6 * (R.card : ℝ) * roughDensity F y h * q ^ (n - d₂ - d₁) +
        q ^ n * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))) := by
      have hV_eq : OddGoldbach.vectors (n - d₂ - d₁) =
          (Finset.univ : Finset (Fin (n - d₂ - d₁) → F)).image
            (fun a => ∑ i : Fin (n - d₂ - d₁), Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val) := by
        ext x
        rw [mem_dswV_iff_V, OddGoldbach.mem_vectors]
        simp [DswCubicOT.V, Polynomial.mem_degreeLT]
      have hterm_eq : ∀ r ∈ R,
          |∑ x ∈ OddGoldbach.vectors (n - d₂ - d₁),
            let A := A₀ r + r.2 * x
            let C_val := C₀ r + C (slope : F) * r.1 * x
            if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
              (-1 : ℝ) ^ (normalizedFactors A).card * (-1 : ℝ) ^ (normalizedFactors C_val).card
            else 0| =
          ‖∑ x ∈ (Finset.univ : Finset (Fin (n - d₂ - d₁) → F)).image
              (fun a => ∑ i : Fin (n - d₂ - d₁), Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val),
            let A := A₀ r + r.2 * x
            let C_val := C₀ r + C (slope : F) * r.1 * x
            if Squarefree (A * C_val) ∧
                ∀ P ∈ (Finset.range (y + 1)).biUnion (fun k =>
                  ((Finset.univ : Finset (Fin k → F)).image
                    (fun a => ∑ i : Fin k, Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val)).image
                    (fun z => (Polynomial.X : Polynomial F) ^ k + z)),
                  Irreducible P → ¬ P ∣ A * C_val
            then ((-1 : ℂ) ^ (normalizedFactors A).card) * ((-1 : ℂ) ^ (normalizedFactors C_val).card) * 1
            else 0‖ := by
        intro r _
        rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum, hV_eq]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only
        have hr_iff : OddGoldbach.rough y ((A₀ r + r.2 * x) * (C₀ r + C (slope : F) * r.1 * x)) ↔
            ∀ P ∈ (Finset.range (y + 1)).biUnion (fun k =>
              ((Finset.univ : Finset (Fin k → F)).image
                (fun a => ∑ i : Fin k, Polynomial.C (a i) * (Polynomial.X : Polynomial F) ^ i.val)).image
                (fun z => (Polynomial.X : Polynomial F) ^ k + z)),
              Irreducible P → ¬ P ∣ (A₀ r + r.2 * x) * (C₀ r + C (slope : F) * r.1 * x) := by
          unfold OddGoldbach.rough
          constructor
          · intro hr P hPu hPi; obtain ⟨hPm, hPd⟩ := mem_dswUpto_iff.mp hPu
            exact hr P (OddGoldbach.mem_primeSet.mpr ⟨hPm, hPi, hPd⟩)
          · intro hr P hP; obtain ⟨hPm, hPi, hPd⟩ := OddGoldbach.mem_primeSet.mp hP
            exact hr P (mem_dswUpto_iff.mpr ⟨hPm, hPd⟩) hPi
        by_cases hc : Squarefree ((A₀ r + r.2 * x) * (C₀ r + C (slope : F) * r.1 * x)) ∧
            OddGoldbach.rough y ((A₀ r + r.2 * x) * (C₀ r + C (slope : F) * r.1 * x))
        · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, hr_iff.mp hc.2⟩, mul_one]
          push_cast; rfl
        · rw [ite_eq_right hc, ite_eq_right (fun h' => hc ⟨h'.1, hr_iff.mpr h'.2⟩), Complex.ofReal_zero]
      have hmul_qn := (div_le_iff₀ (by positivity : (0 : ℝ) < q ^ n)).mp hwide_call
      have hpow_div : q ^ n / q ^ (d₂ + d₁) = q ^ (n - d₂ - d₁) := by
        rw [div_eq_iff (by positivity : q ^ (d₂ + d₁) ≠ 0), ← pow_add, show n - d₂ - d₁ + (d₂ + d₁) = n by omega]
      calc
        |∑ r ∈ R, _|
          ≤ ∑ r ∈ R, |∑ x ∈ OddGoldbach.vectors (n - d₂ - d₁), _| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ r ∈ R, ‖_‖ := Finset.sum_congr rfl hterm_eq
        _ ≤ (B_wide * κ ^ 6 * (R.card : ℝ) * roughDensity F y h / q ^ (d₂ + d₁) +
              q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ)))) * q ^ n := hmul_qn
        _ = B_wide * κ ^ 6 * (R.card : ℝ) * roughDensity F y h * (q ^ n / q ^ (d₂ + d₁)) +
              q ^ n * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))) := by ring
        _ = B_wide * κ ^ 6 * (R.card : ℝ) * roughDensity F y h * q ^ (n - d₂ - d₁) +
              q ^ n * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))) := by rw [hpow_div]
    -- Bound `R.card * q^{n - d₂ - d₁}` for `d₂ = 0` vs `d₂ > 0`!
    have hsub : R ⊆ Slice.marks y d₁ h ×ˢ Slice.marks y d₂ h := Finset.filter_subset _ _
    have hnat : R.card ≤ (Slice.marks y d₁ h).card * (Slice.marks y d₂ h).card :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_product _ _)
    have hD1_c := Slice.marks_size h (by omega : 0 < y) hd1_pos
    have hR_bd :
        B_wide * κ ^ 6 * (R.card : ℝ) * roughDensity F y h * q ^ (n - d₂ - d₁) ≤
        if d₂ = 0 then B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ)
        else B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) ^ 2 := by
      by_cases hd20 : d₂ = 0
      · rw [ite_eq_left hd20]
        have hE0 : ((Slice.marks y d₂ h).card : ℝ) ≤ 1 := by
          have hsub0 : Slice.marks y d₂ h ⊆ OddGoldbach.monics 0 := fun E hE =>
            OddGoldbach.mem_monics.mpr (hd20 ▸ Slice.marks_monic hE)
          exact_mod_cast (Finset.card_le_card hsub0).trans_eq (by rw [OddGoldbach.card_monics, pow_zero])
        have hR0 : (R.card : ℝ) ≤ q ^ d₁ / (y : ℝ) := by
          calc
            (R.card : ℝ) ≤ ((Slice.marks y d₁ h).card : ℝ) * ((Slice.marks y d₂ h).card : ℝ) := by exact_mod_cast hnat
            _ ≤ (q ^ d₁ / (y : ℝ)) * 1 := mul_le_mul hD1_c hE0 (Nat.cast_nonneg _) (by positivity)
            _ = q ^ d₁ / (y : ℝ) := mul_one _
        have hpow0 : q ^ d₁ * q ^ (n - d₂ - d₁) = q ^ n := by
          rw [← pow_add, show d₁ + (n - d₂ - d₁) = n by omega]
        calc
          B_wide * κ ^ 6 * (R.card : ℝ) * roughDensity F y h * q ^ (n - d₂ - d₁)
            ≤ B_wide * κ ^ 6 * (q ^ d₁ / (y : ℝ)) * roughDensity F y h * q ^ (n - d₂ - d₁) := by
              have hnn : 0 ≤ B_wide * κ ^ 6 := by positivity
              gcongr
          _ = B_wide * κ ^ 6 * (q ^ d₁ * q ^ (n - d₂ - d₁)) * roughDensity F y h / (y : ℝ) := by ring
          _ = B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) := by rw [hpow0]
      · rw [ite_eq_right hd20]
        have hD2_c := Slice.marks_size h (by omega : 0 < y) (Nat.pos_of_ne_zero hd20)
        have hR1 : (R.card : ℝ) ≤ q ^ (d₁ + d₂) / (y : ℝ) ^ 2 := by
          calc
            (R.card : ℝ) ≤ ((Slice.marks y d₁ h).card : ℝ) * ((Slice.marks y d₂ h).card : ℝ) := by exact_mod_cast hnat
            _ ≤ (q ^ d₁ / (y : ℝ)) * (q ^ d₂ / (y : ℝ)) := mul_le_mul hD1_c hD2_c (Nat.cast_nonneg _) (by positivity)
            _ = q ^ (d₁ + d₂) / (y : ℝ) ^ 2 := by rw [pow_add]; ring
        have hpow1 : q ^ (d₁ + d₂) * q ^ (n - d₂ - d₁) = q ^ n := by
          rw [← pow_add, show d₁ + d₂ + (n - d₂ - d₁) = n by omega]
        calc
          B_wide * κ ^ 6 * (R.card : ℝ) * roughDensity F y h * q ^ (n - d₂ - d₁)
            ≤ B_wide * κ ^ 6 * (q ^ (d₁ + d₂) / (y : ℝ) ^ 2) * roughDensity F y h * q ^ (n - d₂ - d₁) := by
              have hnn : 0 ≤ B_wide * κ ^ 6 := by positivity
              gcongr
          _ = B_wide * κ ^ 6 * (q ^ (d₁ + d₂) * q ^ (n - d₂ - d₁)) * roughDensity F y h / (y : ℝ) ^ 2 := by ring
          _ = B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) ^ 2 := by rw [hpow1]
    have habs := abs_sub_le (sliceSum n y slope h d₁ d₂)
      (∑ r ∈ R, ∑ x ∈ OddGoldbach.vectors (n - d₂ - d₁),
        let A := A₀ r + r.2 * x
        let C_val := C₀ r + C (slope : F) * r.1 * x
        if Squarefree (A * C_val) ∧ OddGoldbach.rough y (A * C_val) then
          (-1 : ℝ) ^ (normalizedFactors A).card * (-1 : ℝ) ^ (normalizedFactors C_val).card
        else 0) 0
    simp only [sub_zero] at habs
    linarith
  -- Sum all slices `(d₁, d₂)` over `d₁ ∈ D1, d₂ ∈ D2, Q d₁ d₂`!
  have hsum_bd :
      |∑ d₁ ∈ D1, ∑ d₂ ∈ D2.filter (fun d₂ => Q d₁ d₂),
          f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) * sliceSum n y slope h d₁ d₂| ≤
        B_emp * κ ^ 4 * q ^ n * roughDensity F y h +
        ((n : ℝ) + 1) ^ 2 * E_sq +
        ((n : ℝ) + 1) ^ 2 * q ^ n * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))) +
        ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) * ((1 + rate 2 0) * q ^ n * roughDensity F y h / (y : ℝ) ^ 2) +
        ((n : ℝ) + 1) * (B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ)) +
        ((n : ℝ) + 1) ^ 2 * (B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) ^ 2) := by
    -- Pointwise bound each `(d₁, d₂)` term by `|sliceSum|` (using `|f| ≤ 1, |g| ≤ 1`) and split by `(0, 0)` vs near vs far!
    have hpt_fg : ∀ d₁ ∈ D1, ∀ d₂ ∈ D2.filter (fun d₂ => Q d₁ d₂),
        |f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) * sliceSum n y slope h d₁ d₂| ≤
        |sliceSum n y slope h d₁ d₂| := fun d₁ hd₁ d₂ hd₂ => by
      rw [abs_mul, abs_mul]
      have h1 : |f ((d₁ : ℝ) / (n : ℝ))| * |g ((d₂ : ℝ) / (n : ℝ))| ≤ 1 :=
        (mul_le_mul (hf _ (Finset.mem_filter.mp hd₁).2)
          (hg _ (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).2) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (one_mul _)
    have hD1_card : (D1.card : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
    have hD2_card : ∀ d₁, ((D2.filter (fun d₂ => Q d₁ d₂)).card : ℝ) ≤ (n : ℝ) + 1 := fun d₁ => by
      exact_mod_cast ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans_eq (Finset.card_range (n + 1))
    -- Bound each term by a clean sum of indicator pieces so summing is completely mechanical!
    let P_tot := (D1.sigma fun d₁ => D2.filter (fun d₂ => Q d₁ d₂))
    have htri1 :
        |∑ d₁ ∈ D1, ∑ d₂ ∈ D2.filter (fun d₂ => Q d₁ d₂),
            f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) * sliceSum n y slope h d₁ d₂| ≤
        ∑ p ∈ P_tot, |sliceSum n y slope h p.1 p.2| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun d₁ hd₁ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ hd₂ => hpt_fg d₁ hd₁ d₂ hd₂)).trans_eq ?_
      rw [Finset.sum_sigma]
    have hpt_split : ∀ p ∈ P_tot,
        |sliceSum n y slope h p.1 p.2| ≤
          (if p.1 = 0 ∧ p.2 = 0 then B_emp * κ ^ 4 * q ^ n * roughDensity F y h else 0) +
          E_sq +
          q ^ n * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))) +
          (if ¬ n ≤ (p.1 - p.2) ^ 2 then (1 + rate 2 0) * q ^ n * roughDensity F y h / (y : ℝ) ^ 2 else 0) +
          (if p.2 = 0 then B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) else 0) +
          (B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) ^ 2) := by
      intro p hp
      obtain ⟨hd1, hd2'⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hd2, hQ12⟩ := Finset.mem_filter.mp hd2'
      have hd21 : p.2 ≤ p.1 := hQ p.1 p.2 hQ12
      have hnn1 : 0 ≤ B_emp * κ ^ 4 * q ^ n * roughDensity F y h := by positivity
      have hnn2 : 0 ≤ E_sq := by positivity
      have hnn3 : 0 ≤ q ^ n * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))) := by positivity
      have hnn4 : 0 ≤ (1 + rate 2 0) * q ^ n * roughDensity F y h / (y : ℝ) ^ 2 := by
        have := (positive_rate 0).le; positivity
      have hnn5 : 0 ≤ B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) := by positivity
      have hnn6 : 0 ≤ B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) ^ 2 := by positivity
      by_cases h00 : p.1 = 0 ∧ p.2 = 0
      · rw [h00.1, h00.2]
        have h1 := h00_bd
        simp only [and_self, ite_true]
        split_ifs <;> linarith [h1, hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
      · by_cases hfar : n ≤ (p.1 - p.2) ^ 2
        · have h1 := hslice_far p.1 hd1 p.2 hd2 hd21 hfar
          by_cases hp2 : p.2 = 0
          · rw [ite_eq_left hp2] at h1
            split_ifs <;> linarith [h1, hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
          · rw [ite_eq_right hp2] at h1
            split_ifs <;> linarith [h1, hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
        · have h1 := hslice_near p.1 hd1 p.2 hd2 hd21 hfar h00
          simp only [h00, hfar, not_false_eq_true, ite_false, ite_true]
          split_ifs <;> linarith [h1, hnn1, hnn2, hnn3, hnn4, hnn5, hnn6]
    refine htri1.trans ((Finset.sum_le_sum hpt_split).trans ?_)
    simp only [Finset.sum_add_distrib]
    have hPtot_card : (P_tot.card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc
        ∑ d₁ ∈ D1, ((D2.filter (fun d₂ => Q d₁ d₂)).card : ℝ)
          ≤ ∑ _d₁ ∈ D1, ((n : ℝ) + 1) := Finset.sum_le_sum fun d₁ _ => hD2_card d₁
        _ = (D1.card : ℝ) * ((n : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hD1_card (by positivity)
        _ = ((n : ℝ) + 1) ^ 2 := by ring
    have hsum00 : (∑ p ∈ P_tot, if p.1 = 0 ∧ p.2 = 0 then B_emp * κ ^ 4 * q ^ n * roughDensity F y h else 0) ≤
        B_emp * κ ^ 4 * q ^ n * roughDensity F y h := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard1 : (P_tot.filter (fun p => p.1 = 0 ∧ p.2 = 0)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b hb => ?_
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        cases a; cases b; dsimp only at ha' hb'
        rw [ha'.1, ha'.2, hb'.1, hb'.2]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1 : ((P_tot.filter _).card : ℝ) ≤ 1) (by positivity)).trans_eq (one_mul _)
    have hsum_near : (∑ p ∈ P_tot, if ¬ n ≤ (p.1 - p.2) ^ 2 then (1 + rate 2 0) * q ^ n * roughDensity F y h / (y : ℝ) ^ 2 else 0) ≤
        ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) * ((1 + rate 2 0) * q ^ n * roughDensity F y h / (y : ℝ) ^ 2) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_near : ((P_tot.filter (fun p => ¬ n ≤ (p.1 - p.2) ^ 2)).card : ℝ) ≤ ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) := by
        let M_rt : ℕ := ⌊Real.sqrt (n : ℝ)⌋₊
        have hsub_n : (P_tot.filter (fun p => ¬ n ≤ (p.1 - p.2) ^ 2)).card ≤
            (Finset.range (n + 1) ×ˢ Finset.range (M_rt + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun p => (p.1, p.1 - p.2)) ?_ ?_
          · intro p hp
            obtain ⟨hp1, hnotfar⟩ := Finset.mem_filter.mp hp
            obtain ⟨hd1, _⟩ := Finset.mem_sigma.mp hp1
            have hd1_r := (Finset.mem_filter.mp hd1).1
            have hlt_sq : (p.1 - p.2) ^ 2 < n := by omega
            have hlt_rt : ((p.1 - p.2 : ℕ) : ℝ) < Real.sqrt (n : ℝ) := by
              rw [Real.lt_sqrt (Nat.cast_nonneg _)]; exact_mod_cast hlt_sq
            have hle_M : p.1 - p.2 ≤ M_rt := Nat.le_floor hlt_rt.le
            exact Finset.mem_product.mpr ⟨hd1_r, Finset.mem_range.mpr (Nat.lt_succ_of_le hle_M)⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 : p₁.2 ≤ p₁.1 := hQ p₁.1 p₁.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1).2).2
            have h2 : p₂.2 ≤ p₂.1 := hQ p₂.1 p₂.2 (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂).1).2).2
            have hf1 : p₁.1 = p₂.1 := congrArg Prod.fst heq
            have hf2 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
            have hp2 : p₁.2 = p₂.2 := by omega
            exact Sigma.ext hf1 (heq_of_eq hp2)
        have hM_le : (M_rt : ℝ) ≤ Real.sqrt (n : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
        calc
          ((P_tot.filter _).card : ℝ)
            ≤ ((Finset.range (n + 1) ×ˢ Finset.range (M_rt + 1)).card : ℝ) := by exact_mod_cast hsub_n
          _ = ((n : ℝ) + 1) * ((M_rt : ℝ) + 1) := by rw [Finset.card_product, Finset.card_range, Finset.card_range]; push_cast; ring
          _ ≤ ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_right hcard_near (by have := (positive_rate 0).le; positivity)
    have hsum_u0 : (∑ p ∈ P_tot, if p.2 = 0 then B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) else 0) ≤
        ((n : ℝ) + 1) * (B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard_u0 : (P_tot.filter (fun p => p.2 = 0)).card ≤ n + 1 := by
        have hle : (P_tot.filter (fun p => p.2 = 0)).card ≤ (Finset.range (n + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
          · intro p hp
            exact (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp).1).1).1
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            cases p₁; cases p₂; dsimp only at h1 h2 heq; rw [heq, h1, h2]
        exact hle.trans_eq (Finset.card_range (n + 1))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_u0) (by positivity)
    have hconst1 : (∑ _p ∈ P_tot, E_sq) ≤ ((n : ℝ) + 1) ^ 2 * E_sq := by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hPtot_card (by positivity)
    have hconst2 : (∑ _p ∈ P_tot, q ^ n * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ)))) ≤
        ((n : ℝ) + 1) ^ 2 * q ^ n * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact (mul_le_mul_of_nonneg_right hPtot_card (by positivity)).trans_eq (by ring)
    have hconst3 : (∑ _p ∈ P_tot, B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) ^ 2) ≤
        ((n : ℝ) + 1) ^ 2 * (B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hPtot_card (by positivity)
    linarith
  -- Multiply by `n^2 / (q^n * singularSeries F h)` and bound each of the 6 terms by `ε / 8` (total ≤ `6 * ε / 8 < ε`)!
  let fac : ℝ := (n : ℝ) ^ 2 / (q ^ n * singularSeries F h)
  have hfac_nn : 0 ≤ fac := by positivity
  have hn1_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
    linarith
  have hfac_dens : fac * (q ^ n * roughDensity F y h) ≤ C_dens / κ ^ 2 := by
    have h1 : fac * (q ^ n * roughDensity F y h) = (n : ℝ) ^ 2 / singularSeries F h * roughDensity F y h := by
      dsimp only [fac]; field_simp [hqpos.ne', hSh_pos.ne']
    rw [h1]
    calc
      (n : ℝ) ^ 2 / singularSeries F h * roughDensity F y h
        ≤ (n : ℝ) ^ 2 / singularSeries F h * (C_dens * singularSeries F h / ((y : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hdens_bd (by positivity)
      _ = C_dens * ((n : ℝ) / ((y : ℝ) + 1)) ^ 2 := by
          have hy1' : (y : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hSh_pos.ne', hy1']
      _ ≤ C_dens * (1 / κ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hny1_le 2) hCdens_pos.le
      _ = C_dens / κ ^ 2 := by rw [div_pow, one_pow]; ring
  have hT1 : fac * (B_emp * κ ^ 4 * q ^ n * roughDensity F y h) ≤ ε / 8 := by
    have heq : fac * (B_emp * κ ^ 4 * q ^ n * roughDensity F y h) =
        B_emp * κ ^ 4 * (fac * (q ^ n * roughDensity F y h)) := by ring
    rw [heq]
    calc
      B_emp * κ ^ 4 * (fac * (q ^ n * roughDensity F y h))
        ≤ B_emp * κ ^ 4 * (C_dens / κ ^ 2) := mul_le_mul_of_nonneg_left hfac_dens (by positivity)
      _ = B_emp * C_dens * κ ^ 2 := by field_simp [hκ0.ne']
      _ ≤ (B_emp * C_dens + 1) * ((ε / 8) / (B_emp * C_dens + 1)) :=
          mul_le_mul (by linarith) hκ_sqE (by positivity) (by positivity)
      _ = ε / 8 := mul_div_cancel₀ (ε / 8) (by positivity)
  have hT2 : fac * (((n : ℝ) + 1) ^ 2 * E_sq) ≤ ε / 8 := by
    have hn2_le : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 2
    calc
      fac * (((n : ℝ) + 1) ^ 2 * E_sq)
        = (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * E_sq / (q ^ n * singularSeries F h) := by dsimp only [fac]; ring
      _ ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 * E_sq / (q ^ n * singularSeries F 1) := by
          gcongr
      _ = ((n : ℝ) + 1) ^ 4 * E_sq / (q ^ n * singularSeries F 1) := by ring
      _ ≤ ε / 8 := hsq_n
  have hT3 : fac * (((n : ℝ) + 1) ^ 2 * q ^ n * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ)))) ≤ ε / 8 := by
    have hn2_le : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 2
    calc
      fac * (((n : ℝ) + 1) ^ 2 * q ^ n * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))))
        = (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))) / singularSeries F h := by
          dsimp only [fac]; field_simp [hqpos.ne', hSh_pos.ne']
      _ ≤ ((n : ℝ) + 1) ^ 4 * q ^ (-(c_wide * (n : ℝ) ^ (1 / 10 : ℝ))) / singularSeries F 1 := by
          rw [show ((n : ℝ) + 1) ^ 4 = ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 by ring]
          gcongr
      _ ≤ ε / 8 := (div_le_iff₀ hS1_pos).mpr hrpow_n
  have hT4 : fac * (((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) *
      ((1 + rate 2 0) * q ^ n * roughDensity F y h / (y : ℝ) ^ 2)) ≤ ε / 8 := by
    have hrt1 : Real.sqrt (n : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by
      have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg n)]; norm_num; exact_mod_cast hnpos
      linarith
    have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
    have hrt_ge : 16 * C_dens * (1 + rate 2 0) / (κ ^ 4 * (ε / 8)) ≤ Real.sqrt (n : ℝ) := by
      have hc : (16 * C_dens * (1 + rate 2 0) / (κ ^ 4 * (ε / 8))) ^ 2 ≤ (N_near : ℝ) := by
        have h1 := Nat.le_ceil ((16 * C_dens * (1 + rate 2 0) / (κ ^ 4 * (ε / 8))) ^ 2)
        have h2 : (⌈(16 * C_dens * (1 + rate 2 0) / (κ ^ 4 * (ε / 8))) ^ 2⌉₊ : ℝ) ≤ (N_near : ℝ) := by
          dsimp only [N_near]; push_cast; linarith
        exact h1.trans h2
      have h2 : (N_near : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_near
      rw [Real.le_sqrt (by have := (positive_rate 0).le; positivity) hnR_pos.le]
      exact hc.trans h2
    have hmul_rt : ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) / (y : ℝ) ^ 2 ≤ 16 / (κ ^ 2 * Real.sqrt (n : ℝ)) := by
      have hnum : ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) ≤ 4 * (n : ℝ) * Real.sqrt (n : ℝ) := by
        calc ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1)
          ≤ (2 * (n : ℝ)) * (2 * Real.sqrt (n : ℝ)) := mul_le_mul hn1_le hrt1 (by positivity) (by positivity)
          _ = 4 * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
      have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hnR_pos.le).symm
      calc
        ((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) / (y : ℝ) ^ 2
          ≤ 4 * (n : ℝ) * Real.sqrt (n : ℝ) / (y : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
        _ = 4 * ((n : ℝ) / (y : ℝ)) ^ 2 / Real.sqrt (n : ℝ) := by
            rw [div_pow, mul_div_assoc', div_div, div_eq_div_iff (by positivity) (by positivity)]
            have hmul_sq : 4 * (n : ℝ) * Real.sqrt (n : ℝ) * ((y : ℝ) ^ 2 * Real.sqrt (n : ℝ)) =
                4 * (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (y : ℝ) ^ 2 := by ring
            rw [hmul_sq, Real.mul_self_sqrt hnR_pos.le]; ring
        _ ≤ 4 * (2 / κ) ^ 2 / Real.sqrt (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hny_le 2) (by norm_num)) hrt_pos.le
        _ = 16 / (κ ^ 2 * Real.sqrt (n : ℝ)) := by ring
    have heq : fac * (((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) *
        ((1 + rate 2 0) * q ^ n * roughDensity F y h / (y : ℝ) ^ 2)) =
        (((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) / (y : ℝ) ^ 2) * (1 + rate 2 0) *
          (fac * (q ^ n * roughDensity F y h)) := by ring
    rw [heq]
    calc
      (((n : ℝ) + 1) * (Real.sqrt (n : ℝ) + 1) / (y : ℝ) ^ 2) * (1 + rate 2 0) *
          (fac * (q ^ n * roughDensity F y h))
        ≤ (16 / (κ ^ 2 * Real.sqrt (n : ℝ))) * (1 + rate 2 0) * (C_dens / κ ^ 2) := by
          have hr0 := (positive_rate 0).le
          exact mul_le_mul (mul_le_mul_of_nonneg_right hmul_rt (by linarith)) hfac_dens (by positivity) (by positivity)
      _ = 16 * C_dens * (1 + rate 2 0) / (κ ^ 4 * Real.sqrt (n : ℝ)) := by ring
      _ ≤ ε / 8 := by
          rw [div_le_iff₀ (by positivity)]
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < κ ^ 4 * (ε / 8))).mp hrt_ge
          linarith
  have hT5 : fac * (((n : ℝ) + 1) * (B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ))) ≤ ε / 8 := by
    have hny1 : ((n : ℝ) + 1) / (y : ℝ) ≤ 4 / κ := by
      calc ((n : ℝ) + 1) / (y : ℝ) ≤ (2 * (n : ℝ)) / (y : ℝ) := div_le_div_of_nonneg_right hn1_le hy_pos.le
        _ = 2 * ((n : ℝ) / (y : ℝ)) := by ring
        _ ≤ 2 * (2 / κ) := mul_le_mul_of_nonneg_left hny_le (by norm_num)
        _ = 4 / κ := by ring
    have heq : fac * (((n : ℝ) + 1) * (B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ))) =
        B_wide * κ ^ 6 * (((n : ℝ) + 1) / (y : ℝ)) * (fac * (q ^ n * roughDensity F y h)) := by ring
    rw [heq]
    calc
      B_wide * κ ^ 6 * (((n : ℝ) + 1) / (y : ℝ)) * (fac * (q ^ n * roughDensity F y h))
        ≤ B_wide * κ ^ 6 * (4 / κ) * (C_dens / κ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hny1 (by positivity)) hfac_dens (by positivity) (by positivity)
      _ = (4 * B_wide * C_dens) * (κ * κ ^ 2) := by field_simp [hκ0.ne']
      _ ≤ (16 * B_wide * C_dens + 1) * κ ^ 2 := by
          have h1 : κ * κ ^ 2 ≤ κ ^ 2 := by nlinarith
          nlinarith [mul_nonneg (show 0 ≤ 4 * B_wide * C_dens by positivity) (sq_nonneg κ),
            mul_nonneg (show 0 ≤ 12 * B_wide * C_dens by positivity) (sq_nonneg κ)]
      _ ≤ (16 * B_wide * C_dens + 1) * ((ε / 8) / (16 * B_wide * C_dens + 1)) :=
          mul_le_mul_of_nonneg_left hκ_sqW (by positivity)
      _ = ε / 8 := mul_div_cancel₀ (ε / 8) (by positivity)
  have hT6 : fac * (((n : ℝ) + 1) ^ 2 * (B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) ^ 2)) ≤ ε / 8 := by
    have hny2 : ((n : ℝ) + 1) ^ 2 / (y : ℝ) ^ 2 ≤ 16 / κ ^ 2 := by
      have h1 : ((n : ℝ) + 1) / (y : ℝ) ≤ 4 / κ := by
        calc ((n : ℝ) + 1) / (y : ℝ) ≤ (2 * (n : ℝ)) / (y : ℝ) := div_le_div_of_nonneg_right hn1_le hy_pos.le
          _ = 2 * ((n : ℝ) / (y : ℝ)) := by ring
          _ ≤ 2 * (2 / κ) := mul_le_mul_of_nonneg_left hny_le (by norm_num)
          _ = 4 / κ := by ring
      calc
        ((n : ℝ) + 1) ^ 2 / (y : ℝ) ^ 2 = (((n : ℝ) + 1) / (y : ℝ)) ^ 2 := (div_pow _ _ 2).symm
        _ ≤ (4 / κ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = 16 / κ ^ 2 := by ring
    have heq : fac * (((n : ℝ) + 1) ^ 2 * (B_wide * κ ^ 6 * q ^ n * roughDensity F y h / (y : ℝ) ^ 2)) =
        B_wide * κ ^ 6 * (((n : ℝ) + 1) ^ 2 / (y : ℝ) ^ 2) * (fac * (q ^ n * roughDensity F y h)) := by ring
    rw [heq]
    calc
      B_wide * κ ^ 6 * (((n : ℝ) + 1) ^ 2 / (y : ℝ) ^ 2) * (fac * (q ^ n * roughDensity F y h))
        ≤ B_wide * κ ^ 6 * (16 / κ ^ 2) * (C_dens / κ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hny2 (by positivity)) hfac_dens (by positivity) (by positivity)
      _ = (16 * B_wide * C_dens) * κ ^ 2 := by field_simp [hκ0.ne']
      _ ≤ (16 * B_wide * C_dens + 1) * ((ε / 8) / (16 * B_wide * C_dens + 1)) :=
          mul_le_mul (by linarith) hκ_sqW (by positivity) (by positivity)
      _ = ε / 8 := mul_div_cancel₀ (ε / 8) (by positivity)
  have hfinal := mul_le_mul_of_nonneg_left hsum_bd hfac_nn
  change fac * _ ≤ _
  linarith [hfinal, hT1, hT2, hT3, hT4, hT5, hT6]

set_option maxHeartbeats 1200000 in
/-- **Full Characteristic-3 Proposition 3.3 Single-Row Engine** (`ConcreteChar3ReducedClosureCore.concrete_prop33_single_row`):
discharges Field #9, Field #10, and the single-row cells of Field #13! -/
theorem concrete_prop33_single_row_proof {F : Type} [Field F] [Fintype F] [CharP F 3]
    (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ)
    (hδ : 0 < δ)
    (hI : ∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ))
    (hJ : ∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ))
    (hf : ∀ t ∈ I, |f t| ≤ 1) (hg : ∀ t ∈ J, |g t| ≤ 1)
    (hM : ∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi →
      0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) :
    VanishesUniformly (F := F) (fun κ n slope h =>
      directedRoughDiscrepancy F κ n slope h (ZRawType n I f) (ZRawType n J g)) := by
  -- 1. If `I` or `J` is empty, `ZRawType` is identically `0`!
  by_cases hI_emp : I = ∅
  · subst hI_emp
    intro ε hε
    refine ⟨1, zero_lt_one, fun _ _ _ => Filter.Eventually.of_forall fun n slope h _ => ?_⟩
    dsimp only
    have hz : ZRawType n ∅ f = fun _ => 0 := by ext m; simp [ZRawType, Char3ClosureAssembly.ZRaw]
    rw [hz]
    simp [directedRoughDiscrepancy, empiricalPairMeasure, AsymmetricRough.pairSum, modelMeasure, hε.le]
  by_cases hJ_emp : J = ∅
  · subst hJ_emp
    intro ε hε
    refine ⟨1, zero_lt_one, fun _ _ _ => Filter.Eventually.of_forall fun n slope h _ => ?_⟩
    dsimp only
    have hz : ZRawType n ∅ g = fun _ => 0 := by ext m; simp [ZRawType, Char3ClosureAssembly.ZRaw]
    rw [hz]
    simp [directedRoughDiscrepancy, empiricalPairMeasure, AsymmetricRough.pairSum, modelMeasure, hε.le]
  -- 2. Since `I` and `J` are nonempty, `uLo ≤ uHi` and `vLo ≤ vHi`, so `t ≤ 1 - δ` on both `I` and `J`!
  obtain ⟨tI0, htI0⟩ := Set.nonempty_iff_ne_empty.mpr hI_emp
  obtain ⟨tJ0, htJ0⟩ := Set.nonempty_iff_ne_empty.mpr hJ_emp
  have hu_le : uLo ≤ uHi := by
    have := (hI tI0 htI0).1.trans (hI tI0 htI0).2; exact_mod_cast this
  have hv_le : vLo ≤ vHi := by
    have := (hJ tJ0 htJ0).1.trans (hJ tJ0 htJ0).2; exact_mod_cast this
  have hI_top : ∀ t ∈ I, t ≤ 1 - (δ : ℝ) := fun t ht => by
    obtain ⟨_, hv0, _, h1uv⟩ := hM uHi vLo hu_le le_rfl le_rfl hv_le
    have h1 : (uHi : ℝ) ≤ 1 - (δ : ℝ) := by
      have : (δ : ℝ) ≤ 1 - (uHi : ℝ) - (vLo : ℝ) := by have hq := (Rat.cast_le (K := ℝ)).mpr h1uv; push_cast at hq; exact hq
      have : (0 : ℝ) ≤ (vLo : ℝ) := by exact_mod_cast hv0
      linarith
    exact (hI t ht).2.trans h1
  have hJ_top : ∀ t ∈ J, t ≤ 1 - (δ : ℝ) := fun t ht => by
    obtain ⟨hu0, _, _, h1uv⟩ := hM uLo vHi le_rfl hu_le hv_le le_rfl
    have h1 : (vHi : ℝ) ≤ 1 - (δ : ℝ) := by
      have : (δ : ℝ) ≤ 1 - (uLo : ℝ) - (vHi : ℝ) := by have hq := (Rat.cast_le (K := ℝ)).mpr h1uv; push_cast at hq; exact hq
      have : (0 : ℝ) ≤ (uLo : ℝ) := by exact_mod_cast hu0
      linarith
    exact (hJ t ht).2.trans h1
  obtain ⟨CI, hCI_pos, κI, hκI_pos, hmodI⟩ :=
    abs_modelMeasure_ZRawType_le (by exact_mod_cast hδ) I f hI_top hf 1
  obtain ⟨CJ, hCJ_pos, κJ, hκJ_pos, hmodJ⟩ :=
    abs_modelMeasure_ZRawType_le (by exact_mod_cast hδ) J g hJ_top hg 1
  -- 3. Symmetric half-triangle bounds (`d₂ ≤ d₁` directly, `d₁ < d₂` via `pairSum_swap`!).
  have hM_swap : ∀ u v : ℚ, vLo ≤ u → u ≤ vHi → uLo ≤ v → v ≤ uHi →
      0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v := by
    intro u v hu1 hu2 hv1 hv2
    obtain ⟨h1, h2, h3, h4⟩ := hM v u hv1 hv2 hu1 hu2
    rw [max_comm, min_comm] at h3
    exact ⟨h2, h1, h3, by linarith⟩
  intro ε hε
  obtain ⟨κ₁, hκ₁_pos, hH1⟩ := cubic_half_empirical_vanish (F := F) uLo uHi vLo vHi δ I J f g
    (fun d₁ d₂ => d₂ ≤ d₁) (fun _ _ h => h) hδ hI hJ hf hg hM (ε / 3) (by linarith)
  obtain ⟨κ₂, hκ₂_pos, hH2⟩ := cubic_half_empirical_vanish (F := F) vLo vHi uLo uHi δ J I g f
    (fun d₂ d₁ => d₁ < d₂) (fun _ _ h => le_of_lt h) hδ hJ hI hg hf hM_swap (ε / 3) (by linarith)
  let κ₀ : ℝ := min (min κ₁ κ₂) (min (min κI κJ) (min (1 / 2) ((ε / 3) / (CI * CJ + 1))))
  have hκ₀_pos : 0 < κ₀ :=
    lt_min (lt_min hκ₁_pos hκ₂_pos) (lt_min (lt_min hκI_pos hκJ_pos) (lt_min (by norm_num) (by positivity)))
  refine ⟨κ₀, hκ₀_pos, fun κ hκ0 hκle => ?_⟩
  have hκ_1 : κ ≤ κ₁ := hκle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_2 : κ ≤ κ₂ := hκle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_I : κ ≤ κI := hκle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hκ_J : κ ≤ κJ := hκle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hκ_half : κ ≤ 1 / 2 := hκle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hκ_modε : κ ≤ (ε / 3) / (CI * CJ + 1) := hκle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  filter_upwards [hH1 κ hκ0 hκ_1, hH2 κ hκ0 hκ_2, hmodI κ hκ0 hκ_I, hmodJ κ hκ0 hκ_J,
    eventually_ge_atTop 1] with n hn1 hn2 hMI hMJ hnpos slope h hh
  have hmod_prod : |modelMeasure κ n (ZRawType n I f) * modelMeasure κ n (ZRawType n J g)| ≤ ε / 3 := by
    rw [abs_mul, pow_one] at *
    have h1 : |modelMeasure κ n (ZRawType n I f)| * |modelMeasure κ n (ZRawType n J g)| ≤ (CI * κ) * (CJ * κ) :=
      mul_le_mul hMI hMJ (abs_nonneg _) (by positivity)
    have hκsq : κ * κ ≤ κ := by nlinarith
    have h2 : κ * (CI * CJ + 1) ≤ ε / 3 := (le_div_iff₀ (by positivity)).mp hκ_modε
    nlinarith
  unfold directedRoughDiscrepancy
  refine (abs_sub _ _).trans ?_
  suffices hemp : |empiricalPairMeasure F κ n slope h (ZRawType n I f) (ZRawType n J g)| ≤ 2 * (ε / 3) by
    linarith
  unfold empiricalPairMeasure
  rw [pairSum_ZRawType_eq_sum_sliceSum hnpos slope hh I J f g]
  have hSh_pos : 0 < singularSeries F h := singularSeries_pos F (char3_two_lt_card F) hh.1
  have hfac_nn : 0 ≤ (n : ℝ) ^ 2 / ((Fintype.card F : ℝ) ^ n * singularSeries F h) := by positivity
  rw [abs_mul, abs_of_nonneg hfac_nn]
  let D1 := (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ I)
  let D2 := (Finset.range (n + 1)).filter (fun d : ℕ => ((d : ℝ) / (n : ℝ)) ∈ J)
  have hsplit :
      (∑ d₁ ∈ D1, ∑ d₂ ∈ D2,
          f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) * sliceSum n (roughCutoff κ n) slope h d₁ d₂) =
      (∑ d₁ ∈ D1, ∑ d₂ ∈ D2.filter (fun d₂ => d₂ ≤ d₁),
          f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) * sliceSum n (roughCutoff κ n) slope h d₁ d₂) +
      (∑ d₂ ∈ D2, ∑ d₁ ∈ D1.filter (fun d₁ => d₁ < d₂),
          g ((d₂ : ℝ) / (n : ℝ)) * f ((d₁ : ℝ) / (n : ℝ)) *
            sliceSum n (roughCutoff κ n) slope⁻¹ (-C ((slope⁻¹ : Fˣ) : F) * h) d₂ d₁) := by
    have h1 : ∀ d₁ ∈ D1,
        (∑ d₂ ∈ D2, f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) * sliceSum n (roughCutoff κ n) slope h d₁ d₂) =
        (∑ d₂ ∈ D2.filter (fun d₂ => d₂ ≤ d₁),
            f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) * sliceSum n (roughCutoff κ n) slope h d₁ d₂) +
        (∑ d₂ ∈ D2.filter (fun d₂ => ¬ d₂ ≤ d₁),
            f ((d₁ : ℝ) / (n : ℝ)) * g ((d₂ : ℝ) / (n : ℝ)) * sliceSum n (roughCutoff κ n) slope h d₁ d₂) :=
      fun d₁ _ => (Finset.sum_filter_add_sum_filter_not D2 (fun d₂ => d₂ ≤ d₁) _).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_congr rfl fun d₁ _ => ?_
    have hlt : (¬ d₂ ≤ d₁) ↔ d₁ < d₂ := Nat.not_le
    simp only [hlt]
    split_ifs
    · rw [sliceSum_swap hh d₁ d₂, mul_comm (f _) (g _)]
    · rfl
  rw [hsplit]
  have h1 := hn1 slope h hh
  have h2 := hn2 slope⁻¹ (-C ((slope⁻¹ : Fˣ) : F) * h) (invShift_admissible hh)
  rw [singularSeries_invShift] at h2
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hfac_nn).trans ?_
  rw [mul_add]
  linarith [h1, h2]

end

end Conjectures.Goldbach.DswCubic.Prop33Bridge

