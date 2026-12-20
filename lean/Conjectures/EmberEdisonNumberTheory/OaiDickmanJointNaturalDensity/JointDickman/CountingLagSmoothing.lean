import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseShiftedShort
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LagEnvelopeTests

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/PeriodicConvolutionSmoothing.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

noncomputable def residueSmoothed (g : ℕ → ℂ) (q R n : ℕ) : ℂ :=
  (∑ h ∈ range R, g (n+q*(h+1)))/(R : ℂ)

theorem norm_sub_average_le (A : ℂ) (B : ℕ → ℂ) {R : ℕ} (hR : 0 < R)
    {E : ℝ} (hE : ∀ h < R, ‖A-B h‖ ≤ E) :
    ‖A-(∑ h ∈ range R, B h)/(R : ℂ)‖ ≤ E := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have he : A-(∑ h ∈ range R, B h)/(R : ℂ) =
      (∑ h ∈ range R, (A-B h))/(R : ℂ) := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
  rw [he,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hRr).mpr
  calc
    _ ≤ ∑ h ∈ range R, ‖A-B h‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ range R, E := sum_le_sum (fun h hh => hE h (mem_range.mp hh))
    _ = _ := by simp; ring

theorem periodicConvolution_smoothing (K : ℕ → ℝ) (g : ℕ → ℂ)
    {q R : ℕ} (F : ZMod q → ℝ) (hR : 0 < R) (N v : ℕ)
    {G W : ℝ} (hG : ∀ n, ‖g n‖ ≤ G) (hF : ∀ r, |F r| ≤ W) :
    ‖(∑ j ∈ range (N+1), (K j : ℂ)*(F (j : ZMod q) : ℂ)*g (v+j))-
      ∑ j ∈ range (N+1), (K j : ℂ)*(F (j : ZMod q) : ℂ)*residueSmoothed g q R (v+j)‖ ≤
        W*G*finiteCoefficientVariation K N*(q*R : ℕ) := by
  let g' : ℕ → ℂ := fun n => (F ((n : ZMod q)-(v : ZMod q)) : ℂ)*g n
  have hG0 : 0 ≤ G := (norm_nonneg (g 0)).trans (hG 0)
  have hW0 : 0 ≤ W := (abs_nonneg (F 0)).trans (hF 0)
  have hg' n : ‖g' n‖ ≤ W*G := by
    dsimp only [g']
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hF _) (hG n) (norm_nonneg _) hW0
  have hphase (j h : ℕ) :
      F (((v+q*(h+1)+j : ℕ) : ZMod q)-(v : ZMod q)) = F (j : ZMod q) := by
    congr 1
    push_cast
    simp
  have hbase (j : ℕ) : F (((v+j : ℕ) : ZMod q)-(v : ZMod q)) = F (j : ZMod q) := by
    congr 1
    push_cast
    ring
  let A : ℂ := ∑ j ∈ range (N+1), (K j : ℂ)*(F (j : ZMod q) : ℂ)*g (v+j)
  let V : ℕ → ℂ := fun h => ∑ j ∈ range (N+1),
    (K j : ℂ)*(F (j : ZMod q) : ℂ)*g (v+j+q*(h+1))
  have hshift (h : ℕ) (hh : h < R) :
      ‖A-V h‖ ≤ W*G*finiteCoefficientVariation K N*(q*R : ℕ) := by
    have hshiftBound := finiteConvolution_shift_bound K g' N v (q*(h+1)) hg'
    simp only [finiteConvolution,g',hphase,hbase] at hshiftBound
    have hV : (∑ j ∈ range (N+1), (K j : ℂ)*((F (j : ZMod q) : ℂ)*g (v+q*(h+1)+j))) = V h := by
      apply sum_congr rfl
      intro j _
      rw [show v+q*(h+1)+j = v+j+q*(h+1) by omega]
      ring
    simp only [hV] at hshiftBound
    have hA : (∑ j ∈ range (N+1), (K j : ℂ)*((F (j : ZMod q) : ℂ)*g (v+j))) = A := by
      dsimp only [A]
      apply sum_congr rfl
      intro j _
      ring
    rw [hA,norm_sub_rev] at hshiftBound
    apply hshiftBound.trans
    have hvar : 0 ≤ finiteCoefficientVariation K N := by
      unfold finiteCoefficientVariation
      positivity
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul_left q (show h+1 ≤ R by omega))
      (by positivity)
  have he : (∑ j ∈ range (N+1), (K j : ℂ)*(F (j : ZMod q) : ℂ)*residueSmoothed g q R (v+j)) =
      (∑ h ∈ range R, V h)/(R : ℂ) := by
    unfold residueSmoothed V
    simp only [← mul_div_assoc,mul_sum]
    rw [← sum_div,sum_comm]
  rw [he]
  exact norm_sub_average_le A V hR hshift

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/ResidueSmoothingIdentity.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Classical

theorem sum_residue_integer_window {q : ℕ} (hq : 0 < q) (R v : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Ioc v (v+q*R), if (n : ZMod q) = (v : ZMod q) then f n else 0) =
      ∑ h ∈ range R, f (v+q*(h+1)) := by
  have hs : (range R).image (fun h => v+q*(h+1)) =
      (Ioc v (v+q*R)).filter (fun n : ℕ => (n : ZMod q) = (v : ZMod q)) := by
    ext n
    simp only [mem_image,mem_filter,mem_Ioc,mem_range]
    constructor
    · rintro ⟨h,hh,rfl⟩
      refine ⟨⟨by nlinarith,by nlinarith⟩,?_⟩
      simp
    · rintro ⟨⟨hvn,hupper⟩,hr⟩
      have hm : n ≡ v [MOD q] := by rwa [ZMod.natCast_eq_natCast_iff] at hr
      have hd : q ∣ n-v := hm.symm.dvd'
      let k := (n-v)/q
      have hk : q*k = n-v := Nat.mul_div_cancel' hd
      have hnv : 0 < n-v := Nat.sub_pos_of_lt hvn
      have hk0 : 0 < k := by nlinarith
      have hnsub : n-v ≤ q*R := by omega
      have hkR : k ≤ R := by nlinarith
      refine ⟨k-1,by omega,?_⟩
      have hk1 : k-1+1=k := by omega
      rw [hk1,hk]
      omega
  rw [← sum_filter,← hs,sum_image]
  intro a _ b _ hab
  nlinarith

theorem residueSmoothed_eq_residueBinAverage {ι : Type*} [Fintype ι]
    (E : ι → Finset ℕ) (ζ : ι → ℂ) (μ : ℂ) (w : ArithmeticFunction ℝ)
    {q R : ℕ} (hq : 0 < q) (hR : 0 < R) (v : ℕ) :
    residueSmoothed (fun n => (binLabel E ζ n-μ)*(w n : ℂ)) q R v =
      (q : ℂ)*residueBinAverage E ζ μ w (v : ZMod q) (q*R : ℕ) v := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  unfold residueSmoothed residueBinAverage
  rw [← Nat.cast_add,Nat.floor_natCast,Nat.floor_natCast,sum_residue_integer_window hq]
  push_cast
  field_simp

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/CoarseResidueSmoothing.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter MeasureTheory Classical PublishedInputs
open scoped Topology

theorem coarse_residue_smoothing_energy
    (hMR : RealShortIntervalInput) (hMRT : ComplexShortIntervalInput)
    (hKMT : CharacterDistanceDivergence) (hM : PrimeReciprocalMertensInput)
    (hSD : SquarefreeSelbergDelangeInput) (hSW : SquarefreeCharacterEstimateInput)
    (hMP : PrimeProductMertensInput)
    {J : ℕ} (hJ : 0 < J) (ζ : Fin (J-1) → ℂ) (hζ : ∀ i, ‖ζ i‖ = 1)
    (μ : ℂ) (hμ : ‖μ‖ ≤ 1)
    (hmean : ∀ D : ℝ, 0 < D → Tendsto (centeredBinPrefix J ζ μ D) atTop (𝓝 0))
    {m : ℕ} (hm : 0 < m) (b : Fin m)
    {q : ℕ} [NeZero q] (A scale : ℕ → ℝ) (R M : ℕ → ℕ) (hA : ∀ B, 0 < A B)
    (hscale : Tendsto scale atTop atTop) (hR : Tendsto R atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ᶠ n in atTop, ∀ (j : ℕ), j ≤ M B →
      (1/(A B*scale n))*(∑ u ∈ Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊,
        ‖residueSmoothed (fun k =>
          (binLabel (fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)) ζ k-μ)*
            (primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b) k : ℂ))
            q (R B) (u+j)‖^2) < ε := by
  have hq : 0 < q := NeZero.pos q
  have hqR : Tendsto (fun B => q*R B) atTop atTop := tendsto_atTop_mono (fun B => by nlinarith : ∀ B, R B ≤ q*R B) hR
  have hs := all_residues_coarse_shifted_short hMR hMRT hKMT hM hSD hSW hMP
    hJ ζ hζ μ hμ hmean hm b (q := q) A scale (fun B => q*R B) M hA hscale hqR
  intro ε hε
  let δ := ε/((q : ℝ)^3+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hs δ hδ,hR.eventually_gt_atTop 0] with B hB hRB
  filter_upwards [hB,(hscale.const_mul_atTop (hA B)).eventually_gt_atTop 0] with n hn hX
  intro j hj
  let E := fun i : Fin (J-1) => primeBin (scale n) J (i.val+1)
  let w := primeSiteWeight (auxiliaryPrimes B) (primeCoarseFeature m B b)
  let g := fun k => (binLabel E ζ k-μ)*(w k : ℂ)
  let I := Ico ⌈A B*scale n⌉₊ ⌊2*(A B*scale n)⌋₊
  have hpoint (u : ℕ) : ‖residueSmoothed g q (R B) (u+j)‖^2 ≤
      (q : ℝ)^2*∑ r : ZMod q, ‖residueBinAverage E ζ μ w r (q*R B : ℕ) (u+j)‖^2 := by
    rw [residueSmoothed_eq_residueBinAverage E ζ μ w hq hRB,norm_mul,Complex.norm_natCast,mul_pow]
    simp only [Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact single_le_sum
      (f := fun r : ZMod q => ‖residueBinAverage E ζ μ w r (q*R B : ℕ) ((u : ℝ)+j)‖^2)
      (fun r _ => sq_nonneg _) (mem_univ ((u : ZMod q)+(j : ZMod q)))
  have hsum := sum_le_sum (fun r (_ : r ∈ (univ : Finset (ZMod q))) => (hn j hj r).le)
  change (∑ r : ZMod q, (1/(A B*scale n))*(∑ u ∈ I,
    ‖residueBinAverage E ζ μ w r (q*R B : ℕ) (u+j)‖^2)) ≤ _ at hsum
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hsum
  calc
    _ ≤ (1/(A B*scale n))*(∑ u ∈ I, (q : ℝ)^2*
        ∑ r : ZMod q, ‖residueBinAverage E ζ μ w r (q*R B : ℕ) (u+j)‖^2) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun u _ => hpoint u)) (by positivity)
    _ = (q : ℝ)^2*∑ r : ZMod q, (1/(A B*scale n))*(∑ u ∈ I,
        ‖residueBinAverage E ζ μ w r (q*R B : ℕ) (u+j)‖^2) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro u _
      ring
    _ ≤ (q : ℝ)^2*((q : ℝ)*δ) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ < ε := by
      dsimp [δ]
      have hden : 0 < (q : ℝ)^3+1 := by positivity
      have he : (q : ℝ)^2*((q : ℝ)*(ε/((q : ℝ)^3+1))) =
          (q : ℝ)^3*ε/((q : ℝ)^3+1) := by ring
      rw [he]
      apply (div_lt_iff₀ hden).mpr
      nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/CountingUpperSmoothing.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem counting_lag_upper_smoothing
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ (T H U : ℕ) (σ : ℝ),
      0 < T → 0 < U → U ≤ T → Real.log T ≤ (B : ℝ)/10 → η*T ≤ H → |σ| ≤ 3 →
      ∀ (a b : Fin m) (q R v : ℕ) (F : ZMod q → ℝ) (g : ℕ → ℂ) (G W : ℝ),
        0 < R → (∀ n, ‖g n‖ ≤ G) → (∀ r, |F r| ≤ W) →
      let K := cutLagWeight H U (fun j => countingTermCoefficient P d m B j c D T σ a b/(j : ℝ))
      ‖(∑ j ∈ range (T+1), (K j : ℂ)*(F (j : ZMod q) : ℂ)*g (v+j))-
        ∑ j ∈ range (T+1), (K j : ℂ)*(F (j : ZMod q) : ℂ)*residueSmoothed g q R (v+j)‖ ≤
          (W*G*C)*(q*R : ℕ)/T := by
  obtain ⟨C,hC,hvar⟩ := counting_lag_upper_variation hM hMP P d hm c hc D hη
  refine ⟨C,hC,?_⟩
  filter_upwards [hvar] with B hB
  intro T H U σ hT hU hUT hlog hH hσ a b q R v F g G W hR hG hF K
  have hG0 : 0 ≤ G := (norm_nonneg (g 0)).trans (hG 0)
  have hW0 : 0 ≤ W := (abs_nonneg (F 0)).trans (hF 0)
  apply (periodicConvolution_smoothing K g F hR T v hG hF).trans
  have hv := hB T H U σ hT hU hUT hlog hH hσ a b
  calc
    _ ≤ W*G*(C/(T : ℝ))*(q*R : ℕ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv (mul_nonneg hW0 hG0)) (Nat.cast_nonneg _)
    _ = _ := by ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Arithmetic/CountingLagSmoothing.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Finset Filter Classical
open scoped Topology

theorem counting_lag_smoothing
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (P : MvPolynomial (Fin 4) ℝ) (d : Fin 4 →₀ ℕ)
    {m : ℕ} (hm : 0 < m) (c : ℕ → ℝ) (hc : c 0 = squarefreeLeadingConstant (1/2))
    (D : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ (T H : ℕ) (σ : ℝ),
      0 < T → Real.log T ≤ (B : ℝ)/10 → η*T ≤ H → |σ| ≤ 3 →
      ∀ (a b : Fin m) (q R v : ℕ) (F : ZMod q → ℝ) (g : ℕ → ℂ) (G W : ℝ),
        0 < R → (∀ n, ‖g n‖ ≤ G) → (∀ r, |F r| ≤ W) →
      let K := cutLagWeight H T (fun j => countingTermCoefficient P d m B j c D T σ a b/(j : ℝ))
      ‖(∑ j ∈ range (T+1), (K j : ℂ)*(F (j : ZMod q) : ℂ)*g (v+j))-
        ∑ j ∈ range (T+1), (K j : ℂ)*(F (j : ZMod q) : ℂ)*residueSmoothed g q R (v+j)‖ ≤
          (W*G*C)*(q*R : ℕ)/T := by
  obtain ⟨C,hC,hvar⟩ := counting_lag_variation hM hMP P d hm c hc D hη
  refine ⟨C,hC,?_⟩
  filter_upwards [hvar] with B hB
  intro T H σ hT hlog hH hσ a b q R v F g G W hR hG hF K
  have hG0 : 0 ≤ G := (norm_nonneg (g 0)).trans (hG 0)
  have hW0 : 0 ≤ W := (abs_nonneg (F 0)).trans (hF 0)
  apply (periodicConvolution_smoothing K g F hR T v hG hF).trans
  have hv := hB T H σ hT hlog hH hσ a b
  calc
    _ ≤ W*G*(C/(T : ℝ))*(q*R : ℕ) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv (mul_nonneg hW0 hG0)) (Nat.cast_nonneg _)
    _ = _ := by ring

end JointDickman

end OAI

end
