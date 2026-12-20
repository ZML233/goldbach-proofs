import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointSplitAverage
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SubsequencePositiveGraph
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeCoarseFeatures

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/HistogramIntegralIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap

theorem integral_oppositeProductSum {q : ℕ} [NeZero q]
    (P : ZMod q → Prop) [DecidablePred P] (W : ℝ → ℂ)
    (A B : ℝ → ZMod q → ℂ)
    (hI : ∀ r, Integrable (fun ξ => W ξ*(A ξ r*B ξ (-r)))) :
    (∫ ξ : ℝ, W ξ*oppositeProductSum P (A ξ) (B ξ)) =
      ∑ r : ZMod q, if P r then ∫ ξ : ℝ, W ξ*(A ξ r*B ξ (-r)) else 0 := by
  have he : (fun ξ => W ξ*oppositeProductSum P (A ξ) (B ξ)) =
      fun ξ => ∑ r : ZMod q, if P r then W ξ*(A ξ r*B ξ (-r)) else 0 := by
    funext ξ
    simp only [oppositeProductSum,mul_sum,mul_ite,mul_zero]
  rw [he,integral_finsetSum]
  · apply sum_congr rfl
    intro r _
    by_cases hr : P r <;> simp only [hr,ite_true,ite_false,integral_zero]
  · intro r _
    by_cases hr : P r
    · simpa only [hr,ite_true] using hI r
    · simp only [hr,ite_false]
      exact integrable_zero ℝ ℂ volume

theorem manuscriptSampledIntegralError_eq {m B q : ℕ} [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (F G : ℝ → ℝ → ℂ)
    (P : ZMod q → Prop) [DecidablePred P] (w : 𝓢(ℝ,ℝ))
    (hI : ∀ r, Integrable (fun ξ => testFourierTransform w ξ*
      (manuscriptFourier m B q J g (F ξ) r*manuscriptFourier m B q J h (G ξ) (-r))))
    (hJ : ∀ r, Integrable (fun ξ => testFourierTransform w ξ*
      (sampledProjectedFourier m B q J g (fun i => F ξ (channelLower (channelFineCount m B) i)) r*
        sampledProjectedFourier m B q J h (fun i => G ξ (channelLower (channelFineCount m B) i)) (-r)))) :
    manuscriptSampledIntegralError m B q J g h F G P w =
      (∑ r : ZMod q, if P r then ∫ ξ : ℝ, testFourierTransform w ξ*
        (manuscriptFourier m B q J g (F ξ) r*manuscriptFourier m B q J h (G ξ) (-r)) else 0)-
      (∑ r : ZMod q, if P r then ∫ ξ : ℝ, testFourierTransform w ξ*
        (sampledProjectedFourier m B q J g (fun i => F ξ (channelLower (channelFineCount m B) i)) r*
          sampledProjectedFourier m B q J h (fun i => G ξ (channelLower (channelFineCount m B) i)) (-r)) else 0) := by
  have hsum (A C : ℝ → ZMod q → ℂ)
      (hh : ∀ r, Integrable (fun ξ => testFourierTransform w ξ*(A ξ r*C ξ (-r)))) :
      Integrable (fun ξ => testFourierTransform w ξ*oppositeProductSum P (A ξ) (C ξ)) := by
    have he : (fun ξ => testFourierTransform w ξ*oppositeProductSum P (A ξ) (C ξ)) =
        fun ξ => ∑ r : ZMod q, if P r then testFourierTransform w ξ*(A ξ r*C ξ (-r)) else 0 := by
      funext ξ
      simp only [oppositeProductSum,mul_sum,mul_ite,mul_zero]
    rw [he]
    apply integrable_finsetSum
    intro r _
    by_cases hr : P r
    · simpa only [hr,ite_true] using hh r
    · simp only [hr,ite_false]
      exact integrable_zero ℝ ℂ volume
  unfold manuscriptSampledIntegralError
  simp_rw [mul_sub]
  rw [integral_sub (hsum _ _ hI) (hsum _ _ hJ),
    integral_oppositeProductSum P _ _ _ hI,integral_oppositeProductSum P _ _ _ hJ]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/HistogramLossBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

theorem histogram_frequency_loss_bound {B m : ℕ} (hB : 1 ≤ B)
    {M₁ M₂ D₁ D₂ b R β : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hβ : |β| ≤ R) :
    let L₁ := (D₁+2*Real.pi*|β| * M₁)*((B : ℝ)*(b*Real.exp 1))
    let L₂ := (D₂+2*Real.pi*|β| * M₂)*((B : ℝ)*(b*Real.exp 1))
    let K := 2*(b*Real.exp 1)*((D₁+2*Real.pi*R*M₁)*M₂+M₁*(D₂+2*Real.pi*R*M₂))+2*M₁*M₂
    2*channelMesh (channelFineCount m B)*(L₁*M₂+M₁*L₂)+2*M₁*M₂*(B : ℝ)^(-(1/80 : ℝ)) ≤
      K*((B : ℝ)*channelMesh (channelFineCount m B)+(B : ℝ)^(-(1/200 : ℝ))) := by
  dsimp only
  let C := 2*(b*Real.exp 1)*((D₁+2*Real.pi*R*M₁)*M₂+M₁*(D₂+2*Real.pi*R*M₂))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hδ : 0 ≤ channelMesh (channelFineCount m B) := by unfold channelMesh; positivity
  have hL₁ : D₁+2*Real.pi*|β| * M₁ ≤ D₁+2*Real.pi*R*M₁ := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 2*Real.pi)) hM₁)
  have hL₂ : D₂+2*Real.pi*|β| * M₂ ≤ D₂+2*Real.pi*R*M₂ := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 2*Real.pi)) hM₂)
  have hlin : 2*channelMesh (channelFineCount m B)*
      ((D₁+2*Real.pi*|β| * M₁)*((B : ℝ)*(b*Real.exp 1))*M₂+
        M₁*((D₂+2*Real.pi*|β| * M₂)*((B : ℝ)*(b*Real.exp 1)))) ≤
      C*((B : ℝ)*channelMesh (channelFineCount m B)) := by
    calc
      _ ≤ 2*channelMesh (channelFineCount m B)*
          ((D₁+2*Real.pi*R*M₁)*((B : ℝ)*(b*Real.exp 1))*M₂+
            M₁*((D₂+2*Real.pi*R*M₂)*((B : ℝ)*(b*Real.exp 1)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL₁ (by positivity)) hM₂)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL₂ (by positivity)) hM₁)
      _ = _ := by dsimp [C]; ring
  have hpow : (B : ℝ)^(-(1/80 : ℝ)) ≤ (B : ℝ)^(-(1/200 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hB) (by norm_num)
  calc
    _ ≤ C*((B : ℝ)*channelMesh (channelFineCount m B))+2*M₁*M₂*(B : ℝ)^(-(1/200 : ℝ)) :=
      (add_le_add) hlin (mul_le_mul_of_nonneg_left hpow (by positivity))
    _ ≤ _ := by
      change _ ≤ (C+2*M₁*M₂)*_
      nlinarith [mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg B) (-(1/200 : ℝ))),
        mul_nonneg (show 0 ≤ 2*M₁*M₂ by positivity)
          (mul_nonneg (Nat.cast_nonneg B) hδ)]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/GroupedKernelFeatures.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

noncomputable def groupedKernelCoefficient {D R : Type*} [Fintype R]
    (δ : ℝ) (K : D × R → D × R → ℝ) (d e : D) : ℝ :=
  δ^2*∑ r, ∑ s, K (d,r) (e,s)

theorem groupedKernelBilinear_eq {D R : Type*} [Fintype D] [Fintype R]
    (δ : ℝ) (K : D × R → D × R → ℝ) (u v : D → ℝ) :
    finiteKernelBilinear (fun _ => δ) K (fun a => u a.1) (fun a => v a.1) =
      ∑ d, ∑ e, groupedKernelCoefficient δ K d e*u d*v e := by
  simp only [finiteKernelBilinear,finiteKernelAction,Fintype.sum_prod_type,
    groupedKernelCoefficient,mul_sum,sum_mul]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  ring

noncomputable def primeCoarseCoefficient (m B : ℕ)
    (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ) :
    Fin m → Fin m → ℝ :=
  groupedKernelCoefficient (channelMesh (channelFineCount m B))
    (fun a b => K (channelIndexEquiv m B a) (channelIndexEquiv m B b))

noncomputable def primeCoarseKernel (m B : ℕ)
    (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
    (x y : auxiliaryPrimes B → Bool) : ℝ :=
  ∑ d, ∑ e, primeCoarseCoefficient m B K d e*
    primeCoarseFeature m B d x*primeCoarseFeature m B e y

theorem coarseLogMassBilinear_features {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ) :
    cellMassBilinear m B (coarseLogMass m B g) (coarseLogMass m B h) K =
      ∑ d, ∑ e, primeCoarseCoefficient m B K d e*
        (∑ x, fullPrimeMass (auxiliaryPrimes B) x*g x*primeCoarseFeature m B d x)*
        (∑ y, fullPrimeMass (auxiliaryPrimes B) y*h y*primeCoarseFeature m B e y) := by
  rw [coarseLogMassBilinear_reindex]
  rw [funext (fun a => groupedManuscriptChannel_coarse_feature hm hB g a),
    funext (fun a => groupedManuscriptChannel_coarse_feature hm hB h a)]
  exact groupedKernelBilinear_eq (D := Fin m) (R := Fin (channelBlockCount m B))
    (channelMesh (channelFineCount m B))
    (fun a b => K (channelIndexEquiv m B a) (channelIndexEquiv m B b))
    (fun d => ∑ x, fullPrimeMass (auxiliaryPrimes B) x*g x*primeCoarseFeature m B d x)
    (fun e => ∑ y, fullPrimeMass (auxiliaryPrimes B) y*h y*primeCoarseFeature m B e y)

theorem sum_four_comm {X Y D E : Type*} [Fintype X] [Fintype Y] [Fintype D] [Fintype E]
    (f : X → Y → D → E → ℝ) :
    (∑ x, ∑ y, ∑ d, ∑ e, f x y d e) = ∑ d, ∑ e, ∑ x, ∑ y, f x y d e := by
  calc
    _ = ∑ x, ∑ d, ∑ y, ∑ e, f x y d e := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = ∑ d, ∑ x, ∑ y, ∑ e, f x y d e := sum_comm
    _ = ∑ d, ∑ x, ∑ e, ∑ y, f x y d e := by
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro d _
      rw [sum_comm]

theorem primeCoarseKernel_test (m B : ℕ)
    (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ)
    (g h : (auxiliaryPrimes B → Bool) → ℝ) :
    (∑ x, ∑ y, fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
      g x*h y*primeCoarseKernel m B K x y) =
      ∑ d, ∑ e, primeCoarseCoefficient m B K d e*
        (∑ x, fullPrimeMass (auxiliaryPrimes B) x*g x*primeCoarseFeature m B d x)*
        (∑ y, fullPrimeMass (auxiliaryPrimes B) y*h y*primeCoarseFeature m B e y) := by
  simp only [primeCoarseKernel,mul_sum,sum_mul]
  rw [sum_four_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem coarseLogMassBilinear_eq_kernel_test {m B : ℕ} (hm : 0 < m) (hB : 0 < B)
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (K : Fin (channelFineCount m B) → Fin (channelFineCount m B) → ℝ) :
    cellMassBilinear m B (coarseLogMass m B g) (coarseLogMass m B h) K =
      ∑ x, ∑ y, fullPrimeMass (auxiliaryPrimes B) x*fullPrimeMass (auxiliaryPrimes B) y*
        g x*h y*primeCoarseKernel m B K x y := by
  rw [coarseLogMassBilinear_features hm hB,primeCoarseKernel_test]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CutNormTriangle.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Classical

theorem kernelCutMaximum_bilinear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → ι → ℝ) (s t : ι → Bool) :
    |realBilinear K (fun i => cutSign (s i)) (fun i => cutSign (t i))| ≤ kernelCutMaximum K :=
  le_sup' (fun st : (ι → Bool) × (ι → Bool) =>
    |realBilinear K (fun i => cutSign (st.1 i)) (fun i => cutSign (st.2 i))|) (mem_univ (s,t))

theorem kernelCutNorm_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K L : ι → ι → ℝ) :
    kernelCutNorm (fun i k => K i k+L i k) ≤ kernelCutNorm K+kernelCutNorm L := by
  unfold kernelCutNorm
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply kernelCutMaximum_le
  intro s t
  have he : realBilinear (fun i k => K i k+L i k) (fun i => cutSign (s i)) (fun i => cutSign (t i)) =
      realBilinear K (fun i => cutSign (s i)) (fun i => cutSign (t i))+
        realBilinear L (fun i => cutSign (s i)) (fun i => cutSign (t i)) := by
    simp [realBilinear,add_mul,sum_add_distrib]
  rw [he]
  exact (abs_add_le _ _).trans
    (add_le_add (kernelCutMaximum_bilinear K s t) (kernelCutMaximum_bilinear L s t))

theorem kernelCutNorm_sub_triangle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K A L : ι → ι → ℝ) :
    kernelCutNorm (fun i k => K i k-L i k) ≤
      kernelCutNorm (fun i k => K i k-A i k)+kernelCutNorm (fun i k => A i k-L i k) := by
  convert kernelCutNorm_add (fun i k => K i k-A i k) (fun i k => A i k-L i k) using 1
  congr 1
  funext i k
  ring

theorem kernelCutNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    kernelCutNorm (fun _ _ : ι => (0 : ℝ)) = 0 := by
  simp [kernelCutNorm,kernelCutMaximum,realBilinear]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/CutNormParameter.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem kernelCutNorm_difference_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K J : ι → ι → ℝ) :
    |kernelCutNorm K-kernelCutNorm J| ≤ kernelAbsoluteMass (fun i k => K i k-J i k) := by
  have h₁ : kernelCutNorm K ≤ kernelCutNorm (fun i k => K i k-J i k)+kernelCutNorm J := by
    convert kernelCutNorm_add (fun i k => K i k-J i k) J using 1
    congr 1
    funext i k
    ring
  have h₂ : kernelCutNorm J ≤ kernelCutNorm (fun i k => J i k-K i k)+kernelCutNorm K := by
    convert kernelCutNorm_add (fun i k => J i k-K i k) K using 1
    congr 1
    funext i k
    ring
  have hb₁ := kernelCutNorm_le_absolute_mass (fun i k => K i k-J i k)
  have hb₂ := kernelCutNorm_le_absolute_mass (fun i k => J i k-K i k)
  have he : kernelAbsoluteMass (fun i k => J i k-K i k) =
      kernelAbsoluteMass (fun i k => K i k-J i k) := by
    simp only [kernelAbsoluteMass,abs_sub_comm]
  rw [he] at hb₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem kernelCutNorm_parameter_bound {M : ℕ} (hM : 0 < M)
    (K J : Fin M → Fin M → ℝ) {C : ℝ}
    (hentry : ∀ i k, |K i k-J i k| ≤ C) :
    |kernelCutNorm K-kernelCutNorm J| ≤ (M : ℝ)*C := by
  apply (kernelCutNorm_difference_bound K J).trans
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  unfold kernelAbsoluteMass
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ hMr).mpr
  calc
    _ ≤ ∑ _i : Fin M, ∑ _k : Fin M, C :=
      sum_le_sum (fun i _ => sum_le_sum (fun k _ => hentry i k))
    _ = _ := by simp; ring

theorem kernelAbsoluteMass_entry_bound {M : ℕ} (hM : 0 < M)
    (K : Fin M → Fin M → ℝ) {C : ℝ} (hentry : ∀ i k, |K i k| ≤ C) :
    kernelAbsoluteMass K ≤ (M : ℝ)*C := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  unfold kernelAbsoluteMass
  simp only [Fintype.card_fin]
  apply (div_le_iff₀ hMr).mpr
  exact (sum_le_sum (fun i _ => sum_le_sum (fun k _ => hentry i k))).trans_eq (by simp; ring)

theorem kernel_error_parameter_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K K' J J' : ι → ι → ℝ) {A B : ℝ}
    (hK : kernelAbsoluteMass (fun i k => K i k-K' i k) ≤ A)
    (hJ : kernelAbsoluteMass (fun i k => J i k-J' i k) ≤ B) :
    |kernelCutNorm (fun i k => K i k-J i k)-kernelCutNorm (fun i k => K' i k-J' i k)| ≤ A+B := by
  apply (kernelCutNorm_difference_bound _ _).trans
  apply le_trans _ (add_le_add hK hJ)
  unfold kernelAbsoluteMass
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  convert abs_sub (K i k-K' i k) (J i k-J' i k) using 1
  congr 1
  ring

end JointDickman

end OAI

end
