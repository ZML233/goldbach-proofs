import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor025
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor026
import Conjectures.CenterManuscripts.EpsCollisionAsymptotic.V1Vendor024

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.RoughShiftCorrelation =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.HighFrequency.RoughShiftCorrelation with local module paths and explicit expressions.

namespace AllScalesEPSElliott.HighFrequency

open MeasureTheory ComplexConjugate
open scoped BigOperators

noncomputable section

private abbrev shortPolynomial (a : ℕ → ℂ) (D : ℕ) :=
  trigSum (Finset.Icc 1 D) (fun z => (z : ℤ)) a

private theorem shortPolynomial_parseval (a : ℕ → ℂ) (D : ℕ) :
    (∫ θ, ‖shortPolynomial a D θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) = ∑ m ∈ Finset.Icc 1 D, ‖a m‖ ^ 2 := by
  let P := shortPolynomial a D
  have ho := (orthonormal_fourier (T := 1)).comp ((↑) : ℕ → ℤ)
    Nat.cast_injective
  have hs := ho.inner_sum a a (Finset.Icc 1 D)
  have ht : ContinuousMap.toLp 2 (@AddCircle.haarAddCircle 1 inferInstance) ℂ P =
      ∑ m ∈ Finset.Icc 1 D, a m • fourierLp 2 (m : ℤ) := by
    simp [P, trigSum, map_sum, map_smul, fourierLp]
  change (∫ θ, ‖P θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) = _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj]
  rw [← MeasureTheory.ContinuousMap.inner_toLp (@AddCircle.haarAddCircle 1 inferInstance), ht]
  exact hs.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private theorem integrable_cont {f : (AddCircle (1 : ℝ)) → ℝ} (h : Continuous f) : Integrable f (@AddCircle.haarAddCircle 1 inferInstance) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem roughFourier_transfer {ι : Type*} (V : Finset ι)
    (B : C((AddCircle (1 : ℝ)), ℂ)) (F G : ι → C((AddCircle (1 : ℝ)), ℂ))
    {τ g k : ℝ} (hτ : 0 < τ) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hG : ∀ i ∈ V, ∀ θ, ‖G i θ‖ ≤ g)
    (hF : ∀ θ, ∑ i ∈ V, ‖F i θ‖ ≤ k) :
    (∫ θ, ∑ i ∈ V, ‖B θ‖ * (‖F i θ‖ * ‖G i θ‖) ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤
      τ / 2 * (∑ i ∈ V, ((∫ θ, ‖F i θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) + ∫ θ, ‖G i θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance))) +
        (g * k / τ ^ 3) * (∫ θ, ‖B θ‖ ^ 4 ∂(@AddCircle.haarAddCircle 1 inferInstance)) := by
  let energy (θ : (AddCircle (1 : ℝ))) := ∑ i ∈ V, (‖F i θ‖ ^ 2 + ‖G i θ‖ ^ 2)
  have henergy (θ) : 0 ≤ energy θ :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he : (∫ θ, energy θ ∂(@AddCircle.haarAddCircle 1 inferInstance)) =
      ∑ i ∈ V, ((∫ θ, ‖F i θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) + ∫ θ, ‖G i θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) := by
    unfold energy
    rw [integral_finsetSum _ (fun i _ => integrable_cont (by fun_prop))]
    apply Finset.sum_congr rfl
    intro i _
    apply integral_add <;> apply integrable_cont <;> fun_prop
  rw [← he, ← integral_const_mul, ← integral_const_mul, ← integral_add]
  · apply integral_mono
    · apply integrable_cont
      fun_prop
    · apply integrable_cont
      dsimp [energy]
      fun_prop
    intro θ
    by_cases hb : ‖B θ‖ ≤ τ
    · apply le_add_of_le_of_nonneg _ (by positivity)
      unfold energy
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ τ * (‖F i θ‖ * ‖G i θ‖) := by gcongr
        _ ≤ τ / 2 * (‖F i θ‖ ^ 2 + ‖G i θ‖ ^ 2) := by
          nlinarith only [mul_nonneg hτ.le (sq_nonneg (‖F i θ‖ - ‖G i θ‖))]
    · apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (henergy θ))
      have hsmall : ‖B θ‖ * τ ^ 3 ≤ ‖B θ‖ ^ 4 := by
        calc
          _ ≤ ‖B θ‖ * ‖B θ‖ ^ 3 := by gcongr; exact le_of_not_ge hb
          _ = _ := by ring
      calc
        _ ≤ ∑ i ∈ V, ‖B θ‖ * (‖F i θ‖ * g) := by
          apply Finset.sum_le_sum
          intro i hi
          gcongr
          exact hG i hi θ
        _ = ‖B θ‖ * (∑ i ∈ V, ‖F i θ‖) * g := by
          simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ ≤ ‖B θ‖ * k * g := by gcongr; apply hF
        _ = (g * k / τ ^ 3) * (‖B θ‖ * τ ^ 3) := by field_simp
        _ ≤ _ := by gcongr
  · apply integrable_cont
    dsimp [energy]
    fun_prop
  · apply integrable_cont
    fun_prop

private theorem coeff_integral (a : ℕ → ℂ) {n D : ℕ} (hn : n ∈ Finset.Icc 1 D) :
    (∫ θ : (AddCircle (1 : ℝ)), fourier (n : ℤ) θ * conj (shortPolynomial a D θ) ∂(@AddCircle.haarAddCircle 1 inferInstance)) = conj (a n) := by
  rw [← MeasureTheory.ContinuousMap.inner_toLp (@AddCircle.haarAddCircle 1 inferInstance)]
  have ho := (orthonormal_fourier (T := 1)).comp ((↑) : ℕ → ℤ) Nat.cast_injective
  simp only [shortPolynomial, trigSum, map_sum, map_smul]
  simpa [fourierLp, Function.comp_def] using ho.inner_left_sum a hn

private abbrev roughMultiplier (Z : Finset ℕ) (w : ℕ → ℂ) : C((AddCircle (1 : ℝ)), ℂ) :=
  trigSum Z (fun z => (z:ℤ)) w

private theorem roughConvolution (D : ℕ) (Z : Finset ℕ) (w f g : ℕ → ℂ)
    (hZ : ∀ z ∈ Z, z ≤ 2 * D) :
    (∫ θ, roughMultiplier Z w θ * shortPolynomial f D θ *
        conj (shortPolynomial g (3 * D) θ) ∂(@AddCircle.haarAddCircle 1 inferInstance)) =
      ∑ z ∈ Z, ∑ m ∈ Finset.Icc 1 D, w z * f m * conj (g (z + m)) := by
  let P := shortPolynomial g (3 * D)
  have he (θ : (AddCircle (1 : ℝ))) :
      roughMultiplier Z w θ * shortPolynomial f D θ * conj (P θ) =
        ∑ z ∈ Z, ∑ m ∈ Finset.Icc 1 D,
          (w z * f m) * (fourier ((z + m : ℕ) : ℤ) θ * conj (P θ)) := by
    simp only [roughMultiplier, shortPolynomial, trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum, Nat.cast_add, fourier_add]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro m _
    ring
  change (∫ θ, roughMultiplier Z w θ * shortPolynomial f D θ * conj (P θ) ∂(@AddCircle.haarAddCircle 1 inferInstance)) = _
  simp_rw [he]
  have hi (z m : ℕ) : Integrable (fun θ : (AddCircle (1 : ℝ)) =>
      (w z * f m) * (fourier ((z + m : ℕ) : ℤ) θ * conj (P θ))) (@AddCircle.haarAddCircle 1 inferInstance) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun z _ => integrable_finsetSum _ fun m _ => hi z m)]
  apply Finset.sum_congr rfl
  intro z hz
  rw [integral_finsetSum _ (fun m _ => hi z m)]
  apply Finset.sum_congr rfl
  intro m hm
  have hz' := hZ z hz
  have hm' := Finset.mem_Icc.mp hm
  rw [integral_const_mul, coeff_integral g (Finset.mem_Icc.mpr (by omega) : z + m ∈ Finset.Icc 1 (3 * D))]

private theorem supBound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (D : ℕ) (θ : (AddCircle (1 : ℝ))) :
    ‖shortPolynomial f D θ‖ ≤ D := by
  simp only [shortPolynomial, trigSum, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 D, (1:ℝ) := Finset.sum_le_sum fun m _ => by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]; exact hf m
    _ = _ := by simp

private theorem energyBound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (D : ℕ) :
    (∫ θ, ‖shortPolynomial f D θ‖^2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤ D := by
  rw [shortPolynomial_parseval]
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 D, (1:ℝ) := Finset.sum_le_sum fun m _ =>
      by simpa using pow_le_pow_left₀ (norm_nonneg _) (hf m) 2
    _ = _ := by simp

private theorem roughFourier_bound (Y D : ℕ) (f g : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) (hD : 0 < D)
    {L C₄ Cexp : ℝ} (hL : 1 ≤ L) (h₄ : 0 ≤ C₄) (hC : 0 ≤ Cexp)
    (B : C((AddCircle (1 : ℝ)), ℂ))
    (hmoment : (∫ θ, ‖B θ‖ ^ 4 ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤ C₄ / D * L ^ (-(396 : ℝ) / 100))
    (hshort : ∀ θ : (AddCircle (1 : ℝ)), (∑ v ∈ Finset.range Y,
        ‖shortPolynomial (fun m => f (v+m)) D θ‖) ≤
          Cexp * Y * D * L ^ (-(31 : ℝ) / 100)) :
    (∫ θ, ∑ v ∈ Finset.range Y, ‖B θ‖ *
        (‖shortPolynomial (fun m => f (v+m)) D θ‖ *
         ‖shortPolynomial (fun m => g (v+m)) (3 * D) θ‖)
        ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤ (2 + 3 * Cexp * C₄) * Y * D * L ^ (-(105 : ℝ) / 100) := by
  let F (v : ℕ) := shortPolynomial (fun m => f (v+m)) D
  let G (v : ℕ) := shortPolynomial (fun m => g (v+m)) (3*D)
  let τ := L ^ (-(105 : ℝ) / 100)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hτ : 0 < τ := Real.rpow_pos_of_pos hLpos _
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hbound := roughFourier_transfer (Finset.range Y) B F G
    (g := 3 * (D : ℝ)) hτ (by positivity) (by positivity : 0 ≤ Cexp * Y * D * L ^ (-(31 : ℝ) / 100))
    (fun i _ θ => by simpa [G] using supBound (fun m => g (i+m)) (fun m => hg (i+m)) (3 * D) θ) hshort
  have hen : (∑ i ∈ Finset.range Y, ((∫ θ, ‖F i θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance)) +
      ∫ θ, ‖G i θ‖ ^ 2 ∂(@AddCircle.haarAddCircle 1 inferInstance))) ≤ (Y : ℝ) * (4 * D) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range Y, ((D : ℝ) + (3 * D : ℕ)) :=
        Finset.sum_le_sum fun i _ => add_le_add (energyBound _ (fun m => hf (i+m)) D)
          (energyBound _ (fun m => hg (i+m)) (3*D))
      _ = _ := by simp; ring
  have hpow : L ^ (-(31 : ℝ) / 100) / τ ^ 3 * L ^ (-(396 : ℝ) / 100) ≤ τ := by
    dsimp [τ]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hLpos.le, ← Real.rpow_sub hLpos,
      ← Real.rpow_add hLpos]
    apply Real.rpow_le_rpow_of_exponent_le hL
    norm_num
  apply hbound.trans
  calc
    _ ≤ τ / 2 * ((Y : ℝ) * (4 * D)) +
        (3 * D * (Cexp * Y * D * L ^ (-(31 : ℝ) / 100)) / τ ^ 3) *
            (C₄ / D * L ^ (-(396 : ℝ) / 100)) := by gcongr
    _ = 2 * Y * D * τ + (3 * Cexp * C₄ * Y * D) *
        (L ^ (-(31 : ℝ) / 100) / τ ^ 3 * L ^ (-(396 : ℝ) / 100)) := by
      field_simp
      ring
    _ ≤ 2 * Y * D * τ + (3 * Cexp * C₄ * Y * D) * τ := by gcongr
    _ = _ := by dsimp [τ]; ring

private theorem prefix_difference (F : ℕ → ℂ) (W : ℝ) (hW : ∀ n, ‖F n‖ ≤ W)
    (Y t : ℕ) :
    ‖(∑ v ∈ Finset.range Y, F (v+1)) - ∑ v ∈ Finset.range Y, F (v+t+1)‖ ≤ 2*t*W := by
  let g (n : ℕ) := F (n+1)
  have hs := (Finset.sum_range_add g Y t).symm.trans
    ((congrArg (fun n => ∑ i ∈ Finset.range n, g i) (Nat.add_comm Y t)).trans
      (Finset.sum_range_add g t Y))
  have heq : (∑ v ∈ Finset.range Y, F (v+1)) - ∑ v ∈ Finset.range Y, F (v+t+1) =
      (∑ v ∈ Finset.range t, g v) - ∑ v ∈ Finset.range t, g (Y+v) := by
    simpa only [g, Nat.add_comm t] using sub_eq_sub_iff_add_eq_add.mpr hs
  have hb (q : ℕ) : ‖∑ v ∈ Finset.range t, g (q+v)‖ ≤ t * W := by
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.range t) (g := fun _ => W)
      (fun v _ => hW (q+v+1))
  rw [heq]
  exact (norm_sub_le ..).trans (by have H := hb 0; simp only [zero_add] at H; linarith only [H,hb Y])

private theorem shift_prefix (F : ℕ → ℂ) (W : ℝ) (hW0 : 0 ≤ W) (hW : ∀ n, ‖F n‖ ≤ W)
    (Y D : ℕ) :
    ‖(D:ℂ) * (∑ v ∈ Finset.range Y, F (v+1)) -
      ∑ m ∈ Finset.Icc 1 D, ∑ v ∈ Finset.range Y, F (v+m)‖ ≤ D*(2*D*W) := by
  rw [show (D:ℂ)*(∑ v ∈ Finset.range Y, F (v+1)) =
        ∑ _m ∈ Finset.Icc 1 D, ∑ v ∈ Finset.range Y, F (v+1) by simp, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _m ∈ Finset.Icc 1 D, 2*(D:ℝ)*W := by
      apply Finset.sum_le_sum
      intro m hm
      obtain ⟨hm1,hmD⟩ := Finset.mem_Icc.mp hm
      have he := prefix_difference F W hW Y (m-1)
      simp only [Nat.add_assoc, Nat.sub_add_cancel hm1] at he
      exact he.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.sub_le m 1).trans hmD) (by norm_num)) hW0)
    _ = _ := by simp

theorem rough_progression_correlation {l : ℕ} [NeZero l] (b : ZMod l)
    (Y D : ℕ) (hY : 0 < Y) (hD : 0 < D) (s : Finset ℕ)
    (w f g : ℕ → ℂ) (hs : s ⊆ Finset.Ico D (2*D))
    (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {L C₄ Cexp : ℝ} (hL : 1 ≤ L) (h₄ : 0 ≤ C₄) (hC : 0 ≤ Cexp)
    (hmom : (∫ θ, ‖trigSum s (fun z => (z:ℤ)) w θ‖^4 ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤
      C₄ / D * L^(-(396:ℝ)/100))
    (hshort : ∀ θ : ℝ, (∫ x in (0:ℝ)..Y, ‖shortSum f θ D x‖) ≤
      Cexp * Y * D * L^(-(31:ℝ)/100)) :
    ‖(∑ v ∈ Finset.Icc 1 Y, ∑ z ∈ s, w z *
      (if (v:ZMod l) = b then f v else 0) * conj (g (v+z))) / (Y:ℂ)‖ ≤
      (2+3*Cexp*C₄)*L^(-(105:ℝ)/100) + 2*D*(∑ z ∈ s, ‖w z‖)/Y := by
  let f₁ (v : ℕ) := if (v : ZMod l) = b then f v else 0
  let B := roughMultiplier s w
  let F (v) := ∑ z ∈ s, w z*f₁ v*conj (g (v+z))
  let W := ∑ z ∈ s, ‖w z‖
  have normF₁ (v) : ‖f₁ v‖ ≤ 1 := by dsimp [f₁]; split <;> simp [hf]
  have normF (v) : ‖F v‖ ≤ W := by
    apply (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro z _
    rw [norm_mul,norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) <|
      (mul_le_mul (normF₁ v) (hg _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let V := Finset.range Y
  let P (v : ℕ) := shortPolynomial (fun m => f₁ (v+m)) D
  let Q (v : ℕ) := shortPolynomial (fun m => g (v+m)) (3*D)
  let integrand (v : ℕ) (θ : (AddCircle (1 : ℝ))) := B θ * P v θ * conj (Q v θ)
  have hint (v : ℕ) : (∫ θ, integrand v θ ∂(@AddCircle.haarAddCircle 1 inferInstance)) = ∑ m ∈ Finset.Icc 1 D, F (v+m) := by
    change (∫ θ, B θ * P v θ * conj (Q v θ) ∂(@AddCircle.haarAddCircle 1 inferInstance)) = _
    rw [show (∫ θ, B θ * P v θ * conj (Q v θ) ∂(@AddCircle.haarAddCircle 1 inferInstance)) = _ from
      roughConvolution D s w (fun m => f₁ (v+m)) (fun m => g (v+m))
        (fun z hz => (Finset.mem_Ico.mp (hs hz)).2.le), Finset.sum_comm]
    simp [F, Nat.add_left_comm, Nat.add_comm]
  have hb := roughFourier_bound Y D f₁ g normF₁ hg hD hL h₄ hC B hmom
    (residue_short_polynomial_mean b f D Y _ hshort)
  let T := ∑ m ∈ Finset.Icc 1 D, ∑ v ∈ V, F (v+m)
  have hT : ‖T‖ ≤ (2+3*Cexp*C₄)*Y*D*L^(-(105:ℝ)/100) := by
    calc
      _ = ‖∑ v ∈ V, ∫ θ, integrand v θ ∂(@AddCircle.haarAddCircle 1 inferInstance)‖ := by simp_rw [hint]; rw [Finset.sum_comm]
      _ ≤ ∑ v ∈ V, (∫ θ, ‖integrand v θ‖ ∂(@AddCircle.haarAddCircle 1 inferInstance)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_integral_le_integral_norm _)
      _ = (∫ θ, ∑ v ∈ V, ‖B θ‖*(‖P v θ‖*‖Q v θ‖) ∂(@AddCircle.haarAddCircle 1 inferInstance)) := by
        rw [integral_finsetSum]
        · simp [integrand, mul_assoc]
        · intro v _
          apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
          fun_prop
      _ ≤ _ := hb
  have hp := shift_prefix F W (Finset.sum_nonneg fun _ _ => norm_nonneg _) normF Y D
  have he := (norm_add_le ((D:ℂ)*(∑ v ∈ V, F (v+1)) - T) T).trans (add_le_add hp hT)
  rw [sub_add_cancel, norm_mul, Complex.norm_natCast] at he
  have hDp : 0 < (D:ℝ) := by exact_mod_cast hD
  have hYp : 0 < (Y:ℝ) := by exact_mod_cast hY
  have hS : (∑ v ∈ Finset.Icc 1 Y, F v) = ∑ v ∈ V, F (v+1) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [V, add_comm]
  change ‖(∑ v ∈ Finset.Icc 1 Y, F v)/(Y:ℂ)‖ ≤ _ + 2*D*W/Y
  rw [hS, norm_div, Complex.norm_natCast, div_le_iff₀ hYp, add_mul, div_mul_cancel₀ _ hYp.ne']
  apply le_of_mul_le_mul_left _ hDp
  linarith only [he]

private theorem reciprocal_mass (s : Finset ℕ) {D : ℕ} (hDp : (0:ℝ) < D)
    (hs : s ⊆ Finset.Ico D (2*D)) (a : ℕ → ℂ) (ha : ∀ z ∈ s, ‖a z‖ ≤ 1) :
    (∑ z ∈ s, ‖a z/(z:ℂ)‖) ≤ 1 := by
    calc
      _ ≤ ∑ _z ∈ s, (D:ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro z hz
        rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
        exact (mul_le_of_le_one_left (by positivity) (ha z hz)).trans
          (inv_anti₀ hDp (by exact_mod_cast (Finset.mem_Ico.mp (hs hz)).1))
      _ = s.card / (D:ℝ) := by simp [div_eq_mul_inv]
      _ ≤ 1 := (div_le_one hDp).mpr (by exact_mod_cast (show s.card ≤ D from
        by simpa [two_mul] using Finset.card_le_card hs))

private theorem ratio_scale {L : ℝ} (hlarge : 2 ≤ L) (hLp : 0 < L) : Real.exp (2*L-4*L) * 2 ≤ L^(-(105:ℝ)/100) := by
    rw [show Real.exp (2*L-4*L)*2 = Real.exp (2*L-4*L+Real.log 2) by rw [Real.exp_add, Real.exp_log (by norm_num)], Real.rpow_def_of_pos hLp, Real.exp_le_exp]
    linarith only [Real.log_le_sub_one_of_pos hLp, Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)), hlarge]

theorem rough_shift_saving (hM : MertensInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in Filter.atTop, ∀ (Y D : ℕ) (s : Finset ℕ) (l : ℕ)
      [NeZero l] (b : ZMod l) (a f g : ℕ → ℂ) (Cexp : ℝ),
      0 ≤ Cexp → Real.exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ Real.exp (2*L) →
      Real.exp (4*L) ≤ (Y:ℝ) → s ⊆ Finset.Ico D (2*D) →
      (∀ z ∈ s, ∀ p ∈ primesTo (Real.exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) → (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      (∀ θ : ℝ, (∫ x in (0:ℝ)..Y, ‖shortSum f θ D x‖) ≤ Cexp*Y*D*L^(-(31:ℝ)/100)) →
      ‖(∑ v ∈ Finset.Icc 1 Y, ∑ z ∈ s, (a z/z) *
        (if (v:ZMod l) = b then f v else 0) * conj (g (v+z)))/(Y:ℂ)‖ ≤
        (3+3*Cexp*C)*L^(-(105:ℝ)/100) := by
  obtain ⟨C,hC,hL⟩ := weighted_rough_fourier hM
  refine ⟨C,hC,?_⟩
  filter_upwards [hL, Filter.eventually_ge_atTop (2:ℝ)] with L hfour hlarge
  intro Y D s l _ b a f g Cexp hCexp hd₀ hd₁ hy hs hr ha hf hg hshort
  have hLp : 0 < L := by linarith only [hlarge]
  have hDp : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hd₀
  have hYp : 0 < (Y:ℝ) := (Real.exp_pos _).trans_le hy
  have hD : 0 < D := by exact_mod_cast hDp
  have hY : 0 < Y := by exact_mod_cast hYp
  have hmom := (hfour D s 1 a (by norm_num) hd₀ hs hr ha).2
  simp only [one_mul, neg_div] at hmom ⊢
  apply (rough_progression_correlation b Y D hY hD s (fun z => a z/z) f g hs hf hg
    (L := L) (C₄ := C) (Cexp := Cexp) (by linarith only [hlarge]) hC.le hCexp (by simpa only [neg_div] using hmom) hshort).trans
  have hmass := reciprocal_mass s hDp hs a ha
  have hscale := ratio_scale hlarge hLp
  have hend : 2*(D:ℝ)*(∑ z ∈ s, ‖a z/(z:ℂ)‖)/Y ≤ L^(-(105:ℝ)/100) := by
    calc
      _ ≤ 2*Real.exp (2*L)*1/Real.exp (4*L) := by gcongr
      _ = Real.exp (2*L-4*L)*2 := by rw [Real.exp_sub]; ring
      _ ≤ _ := hscale
  linarith only [hend]

end

end AllScalesEPSElliott.HighFrequency

-- ===== Vendored from Conjectures.Goldbach.Ogp00Additive.RoughMovingCorrelation =====

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- AllScalesEPSElliott.Stage2Elliott.RoughMovingCorrelation with local module paths and explicit expressions.

namespace AllScalesEPSElliott.HighFrequency
open Real Finset Filter MeasureTheory
open scoped ComplexConjugate
noncomputable section

private def zeroAtOrigin (f : ℕ → ℂ) (n : ℕ) := if n = 0 then 0 else f n

private theorem zeroAtOrigin_norm (f : ℕ → ℂ) (hf : ∀ n, 0 < n → ‖f n‖ ≤ 1) (n : ℕ) :
    ‖zeroAtOrigin f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [zeroAtOrigin,hn,Nat.pos_of_ne_zero,hf]

private theorem shortSum_zeroAtOrigin (f : ℕ → ℂ) (θ D x : ℝ) :
    shortSum (zeroAtOrigin f) θ D x = shortSum f θ D x := by
  apply sum_congr rfl
  intro n hn
  have hn' : 0 < n := (le_max_left 1 _).trans (mem_Icc.mp hn).1
  simp [zeroAtOrigin,hn'.ne']

private theorem reciprocal_sum_le (D : ℕ) (hD : 0 < D) (s : Finset ℕ) (a : ℕ → ℂ)
    (hs : s ⊆ Ico D (2*D)) (ha : ∀ z ∈ s, ‖a z‖ ≤ 1) :
    (∑ z ∈ s, ‖a z/(z:ℂ)‖) ≤ 1 := by
  have hDp : 0 < (D:ℝ) := by exact_mod_cast hD
  calc
    _ ≤ ∑ _z ∈ s, (D:ℝ)⁻¹ := by
      apply sum_le_sum
      intro z hz
      rw [norm_div,Complex.norm_natCast,div_eq_mul_inv]
      exact (mul_le_of_le_one_left (by positivity) (ha z hz)).trans
        (inv_anti₀ hDp (by exact_mod_cast (mem_Ico.mp (hs hz)).1))
    _ = s.card/D := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hDp).mpr (by exact_mod_cast
      (show s.card ≤ D from by simpa [two_mul] using card_le_card hs))

theorem moving_rough_fixed_residue (hM : MertensInput) (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (Y D h l : ℕ) [NeZero l] (b : ZMod l)
      (s : Finset ℕ) (a f g : ℕ → ℂ), IsOneBoundedMultiplicative f →
      (∀ n, 0 < n → ‖g n‖ ≤ 1) → 0 < X → X/2 ≤ (Y:ℝ) → (Y:ℝ) ≤ X^2 →
      L^(1000:ℝ) ≤ log X → L ≤ exp (elliottMStar f X/40) →
      exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ exp (2*L) → 0 < h → (h:ℝ) ≤ L →
      s ⊆ Ico D (2*D) → (∀ z ∈ s, ∀ p ∈ primesTo (exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) →
      ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z) *
        (if (v:ZMod l) = b then f v else 0) * g (v+h*z))/(Y:ℂ)‖ ≤
          C*(L^(-(21/20:ℝ)) + h*L^(-(31/20:ℝ))) := by
  obtain ⟨C,hC,hshort⟩ := elliott_rough_short_mean hmrt
  obtain ⟨K,hK,hfour⟩ := weighted_rough_fourier hM
  refine ⟨4+3*C*K,by positivity,?_⟩
  filter_upwards [hshort,hfour,eventually_ge_atTop (10:ℝ)] with L hm hs hL
  intro X Y D h l _ b s a f g hf hg hX hXY hYX hLX hMstar hD₀ hD₁ hh hhL hset hrough ha
  have hLp : 0 < L := by linarith
  have hLm : 1 ≤ L := by linarith
  have hDr : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hD₀
  have hDp : 0 < D := by exact_mod_cast hDr
  have hYp : 0 < Y := by exact_mod_cast (show 0 < (Y:ℝ) by linarith)
  have hr : 0 < (h:ℝ) := by exact_mod_cast hh
  have hpow : 8*L ≤ L^(1000:ℝ) := by
    have hz : 8 ≤ L^(999:ℝ) := by
      apply (show (8:ℝ) ≤ L by linarith).trans (self_le_rpow_of_one_le hLm (by norm_num))
    calc
      _ ≤ L^((1:ℝ))*L^(999:ℝ) := by simpa [mul_comm] using mul_le_mul_of_nonneg_left hz hLp.le
      _ = _ := by rw [← rpow_add hLp]; norm_num
  have hybig : exp (6*L) ≤ (Y:ℝ) := by
    rw [← le_log_iff_exp_le (by exact_mod_cast hYp)]
    have hhlog := log_le_log hX (by linarith only [hXY] : X ≤ (Y:ℝ)*2)
    rw [log_mul (by exact_mod_cast hYp.ne') (by norm_num)] at hhlog
    linarith only [hhlog,hpow,hLX,log_two_lt_d9,hL]
  have heh : (h:ℝ) ≤ exp L := hhL.trans (by linarith only [add_one_le_exp L])
  have hdmax : (↑(h*D):ℝ) ≤ exp (3*L) := by
    rw [Nat.cast_mul,show 3*L=L+2*L by ring,exp_add]
    gcongr
  have hdmin : exp (L^(199/200:ℝ))/2 ≤ (↑(h*D):ℝ) := hD₀.trans
    (by exact_mod_cast Nat.le_mul_of_pos_left D hh)
  let t := s.image (h*·)
  let w (k : ℕ) := a (k/h)/(k/h:ℕ)
  have inj : Set.InjOn (h*·) s := fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hh he
  have hw (z : ℕ) : w (h*z) = a z/z := by simp [w,Nat.mul_div_cancel_left _ hh]
  have ht : t ⊆ Ico (h*D) (2*(h*D)) := by
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp (hset hz)
    exact mem_Ico.mpr ⟨Nat.mul_le_mul_left _ hlo,by
      simpa only [mul_left_comm] using Nat.mul_lt_mul_of_pos_left hhi hh⟩
  have hmom := (hs D s h a (by exact_mod_cast hh.ne') hD₀ hset hrough ha).2
  have hpoly : trigSum t (fun k => (k:ℤ)) w =
      trigSum s (fun z => (h:ℤ)*z) (fun z => a z/z) := by
    simp only [t,trigSum,sum_image inj,hw,Nat.cast_mul]
  have hfour' : (∫ θ, ‖trigSum t (fun k => (k:ℤ)) w θ‖^4 ∂(@AddCircle.haarAddCircle 1 inferInstance)) ≤
      (K*h)/((h*D:ℕ):ℝ)*L^(-(396:ℝ)/100) := by
    rw [hpoly,Nat.cast_mul,mul_comm K (h:ℝ),mul_div_mul_left _ _ hr.ne']
    simpa only [neg_div] using hmom
  have he (θ : ℝ) := hm X Y (h*D:ℕ) f hf hX hXY hYX hLX hMstar hdmin
    (hdmax.trans ((exp_le_exp.mpr (by linarith only [hL])).trans hybig)) θ
  have hshort' (θ : ℝ) : (∫ x in (0:ℝ)..Y, ‖shortSum (zeroAtOrigin f) θ (h*D:ℕ) x‖) ≤
      (C*L^(-(1/2:ℝ)))*Y*(h*D:ℕ)*L^(-(31:ℝ)/100) := by
    simp_rw [shortSum_zeroAtOrigin]
    apply (he θ).trans_eq
    rw [show -(81/100:ℝ)= -(1/2:ℝ)+ (-(31:ℝ)/100) by norm_num,rpow_add hLp]
    ring
  have hb := rough_progression_correlation b Y (h*D) hYp (Nat.mul_pos hh hDp)
    t w (zeroAtOrigin f) (fun n => conj (zeroAtOrigin g n)) ht (zeroAtOrigin_norm f hf.2.1)
    (fun n => by simpa using zeroAtOrigin_norm g hg n) hLm (by positivity : 0 ≤ K*(h:ℝ))
    (by positivity : 0 ≤ C*L^(-(1/2:ℝ))) hfour' hshort'
  have hcorr : (∑ v ∈ Icc 1 Y, ∑ k ∈ t, w k*(if (v:ZMod l)=b then zeroAtOrigin f v else 0) *
        conj (conj (zeroAtOrigin g (v+k)))) =
      ∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z)*(if (v:ZMod l)=b then f v else 0)*g (v+h*z) := by
    apply sum_congr rfl
    intro v hv
    have hv' : 0 < v := (mem_Icc.mp hv).1
    rw [sum_image inj]
    apply sum_congr rfl
    intro z _
    simp [hw,zeroAtOrigin,hv'.ne']
  rw [hcorr] at hb
  have hmass : (∑ k ∈ t, ‖w k‖) ≤ 1 := by
    simpa only [t,sum_image inj,hw] using reciprocal_sum_le D hDp s a hset ha
  have hend : 2*((h*D:ℕ):ℝ)*(∑ k ∈ t, ‖w k‖)/Y ≤ 2*L^(-(21/20:ℝ)) := by
    calc
      _ ≤ 2*exp (3*L)*1/exp (6*L) := by gcongr
      _ = 2*exp (-(3*L)) := by rw [show -(3*L)=3*L-6*L by ring,exp_sub]; ring
      _ ≤ _ := by
        rw [rpow_def_of_pos hLp]
        gcongr
        linarith only [log_le_sub_one_of_pos hLp,hL]
  have heq : L^(-(1/2:ℝ))*L^(-(105:ℝ)/100) = L^(-(31/20:ℝ)) := by
    rw [← rpow_add hLp]; norm_num
  have h105 : -(105:ℝ)/100 = -(21/20:ℝ) := by norm_num
  apply hb.trans
  calc
    _ ≤ (2+3*(C*L^(-(1/2:ℝ)))*(K*h))*L^(-(105:ℝ)/100) + 2*L^(-(21/20:ℝ)) := add_le_add le_rfl hend
    _ = 4*L^(-(21/20:ℝ)) + (3*C*K)*(h*L^(-(31/20:ℝ))) := by
      rw [← heq,h105]
      ring
    _ ≤ _ := by
      have h₁ := mul_nonneg (show 0 ≤ 3*C*K by positivity) (rpow_nonneg hLp.le (-(21/20:ℝ)))
      have h₂ := mul_nonneg (show 0 ≤ (h:ℝ) by positivity) (rpow_nonneg hLp.le (-(31/20:ℝ)))
      linarith only [h₁,h₂]

theorem moving_rough_residue (hM : MertensInput) (hmrt : MRTShortExponentialInput) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ (X : ℝ) (Y D h l : ℕ) [NeZero l] (b : ZMod l)
      (s : Finset ℕ) (a f g : ℕ → ℂ), IsOneBoundedMultiplicative f →
      (∀ n, 0 < n → ‖g n‖ ≤ 1) → 0 < X → X/2 ≤ (Y:ℝ) → (Y:ℝ) ≤ X^2 →
      L^(1000:ℝ) ≤ log X → L ≤ exp (elliottMStar f X/40) →
      exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ exp (2*L) → 0 < h → (h:ℝ) ≤ L →
      s ⊆ Ico D (2*D) → (∀ z ∈ s, ∀ p ∈ primesTo (exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) →
      ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z) *
        (if (v:ZMod l) = b*z then f v else 0) * g (v+h*z))/(Y:ℂ)‖ ≤
          l*(C*(L^(-(21/20:ℝ)) + h*L^(-(31/20:ℝ)))) := by
  obtain ⟨C,hC,hest⟩ := moving_rough_fixed_residue hM hmrt
  refine ⟨C,hC,?_⟩
  filter_upwards [hest] with L hest
  intro X Y D h l _ b s a f g hf hg hX hXY hYX hLX hMstar hD₀ hD₁ hh hhL hset hrough ha
  let term (z : ℕ) (c : ZMod l) := ∑ v ∈ Icc 1 Y,
    (a z/z)*(if (v:ZMod l)=c then f v else 0)*g (v+h*z)
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  apply split_shift_residues s (fun z => term z (b*z)*(Y:ℂ)⁻¹)
  intro k
  let t := s.filter (fun z : ℕ => (z:ZMod l)=k)
  have he (z : ℕ) (hz : z ∈ t) : term z (b*z) = term z (b*k) := by rw [(mem_filter.mp hz).2]
  rw [← sum_mul]
  change ‖(∑ z ∈ t, term z (b*z))*(Y:ℂ)⁻¹‖ ≤ _
  rw [sum_congr rfl he]
  have ht : t ⊆ s := filter_subset ..
  have hres := hest X Y D h l (b*k) t a f g hf hg hX hXY hYX hLX hMstar hD₀ hD₁ hh hhL
    (ht.trans hset) (fun z hz => hrough z (ht hz)) (fun z hz => ha z (ht hz))
  rwa [sum_comm,div_eq_mul_inv] at hres

end
end AllScalesEPSElliott.HighFrequency
