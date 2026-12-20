import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointFullArcLaw
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoarseErrorLimit
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.CoefficientRationalArc
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMajorant
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.GraphResidueMean
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.SingularSeriesTruncation
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LogScaleComparison
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.EndpointFourierReflection
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.TwoFormLocalBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/ArithmeticGraphKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

abbrev GraphCoefficientTriple := Finset ℕ × (Finset ℕ × Finset ℕ)

open Classical in
noncomputable def arithmeticGraphTriples (B T : ℕ) : Finset GraphCoefficientTriple :=
  ((auxiliaryPrimes B).powerset ×ˢ
    ((auxiliaryPrimes B).powerset ×ˢ (auxiliaryPrimes B).powerset)).filter
      (fun i => GraphCoefficientAdmissible T i.1 i.2.1 i.2.2)

noncomputable def arithmeticGraphVertexCap (B N : ℕ) : ℕ :=
  (∏ p ∈ auxiliaryPrimes B, p)*N

noncomputable def graphTripleLag (i : GraphCoefficientTriple) : ℤ :=
  coefficientPairLag i.1 i.2.1 i.2.2

noncomputable def graphTripleEdges (N : ℕ) (i : GraphCoefficientTriple) : Finset ℕ :=
  divisorEdgeNew (∏ p ∈ i.2.1, p) (∏ p ∈ i.2.2, p) (∏ p ∈ i.1, p) N (graphTripleLag i)

noncomputable def graphTripleWeight (B L : ℕ) (τ C : ℝ) (T : ℕ)
    (i : GraphCoefficientTriple) (n : ℕ) : ℝ :=
  arithmeticGraphPairWeight B L τ C (amplificationOuterWeight B) (amplificationInnerWeight T)
    (∏ p ∈ i.2.1, p) (∏ p ∈ i.2.2, p) (∏ p ∈ i.1, p) (graphTripleLag i) n

open Classical in
noncomputable def rawArithmeticGraphKernel (B L : ℕ) (τ C : ℝ) (T N : ℕ)
    (j : ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ arithmeticGraphTriples B T,
    if graphTripleLag i = j ∧ n ∈ graphTripleEdges N i then graphTripleWeight B L τ C T i n else 0

theorem graphTriple_lag_mem {B T : ℕ} {i : GraphCoefficientTriple}
    (hi : i ∈ arithmeticGraphTriples B T) : graphTripleLag i ∈ Icc (-(T : ℤ)) T := by
  classical
  have hg := (mem_filter.mp hi).2
  have hlt : |graphTripleLag i| < (T : ℤ) := by
    change |coefficientPairLag i.1 i.2.1 i.2.2| < (T : ℤ)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hg.2.2.1
  exact mem_Icc.mpr ⟨(abs_lt.mp hlt).1.le,(abs_lt.mp hlt).2.le⟩

theorem graphTriple_edges_subset {B T N : ℕ} {i : GraphCoefficientTriple}
    (hi : i ∈ arithmeticGraphTriples B T) :
    graphTripleEdges N i ⊆ Icc 1 (arithmeticGraphVertexCap B N) := by
  classical
  intro n hn
  have hE := mem_powerset.mp (mem_product.mp (mem_product.mp (mem_filter.mp hi).1).2).2
  have hb : (∏ p ∈ i.2.2, p) ∣ ∏ p ∈ auxiliaryPrimes B, p :=
    prod_dvd_prod_of_subset _ _ id hE
  have hp : 0 < ∏ p ∈ auxiliaryPrimes B, p :=
    prod_pos (fun p hp => (auxiliaryPrimes_prime B p hp).pos)
  have hb_le := Nat.le_of_dvd hp hb
  have hn' := mem_Icc.mp (mem_filter.mp hn).1
  exact mem_Icc.mpr ⟨hn'.1,hn'.2.trans (Nat.mul_le_mul_right N hb_le)⟩

theorem arithmeticOffDiagonalGraph_triples (B L : ℕ) (τ C : ℝ)
    (T N : ℕ) (F : ℕ → ℂ) :
    arithmeticOffDiagonalGraph B L τ C T N F =
      (∑ i ∈ arithmeticGraphTriples B T, ∑ n ∈ graphTripleEdges N i,
        graphTripleWeight B L τ C T i n * (star (F n)*F ((n : ℤ)+graphTripleLag i).toNat).re)/(N : ℝ) := by
  classical
  unfold arithmeticOffDiagonalGraph arithmeticGraphTriples
  rw [sum_filter,sum_product]
  congr 1
  apply sum_congr rfl
  intro D _
  rw [sum_product]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro E _
  rfl


theorem arithmeticOffDiagonalGraph_kernel (B L : ℕ) (τ C : ℝ)
    (T N : ℕ) (F : ℕ → ℂ) :
    arithmeticOffDiagonalGraph B L τ C T N F =
      (∑ n ∈ Icc 1 (arithmeticGraphVertexCap B N), ∑ j ∈ Icc (-(T : ℤ)) T,
        rawArithmeticGraphKernel B L τ C T N j n * (star (F n)*F ((n : ℤ)+j).toNat).re)/(N : ℝ) := by
  rw [arithmeticOffDiagonalGraph_triples]
  congr 1
  exact finite_graph_regroup (arithmeticGraphTriples B T) (Icc (-(T : ℤ)) T)
    (Icc 1 (arithmeticGraphVertexCap B N)) graphTripleLag (graphTripleEdges N)
    (graphTripleWeight B L τ C T) (fun j n => (star (F n)*F ((n : ℤ)+j).toNat).re)
    (fun _ hi => graphTriple_lag_mem hi) (fun _ hi => graphTriple_edges_subset hi)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/UniformCoarseChannel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman

open Filter Finset
open scoped Topology NNReal

noncomputable def groupedManuscriptChannel (m B : ℕ)
    (f : (auxiliaryPrimes B → Bool) → ℝ) :
    Fin m × Fin (channelBlockCount m B) → ℝ :=
  finiteChannel (fullPrimeMass (auxiliaryPrimes B)) (fun _ => channelMesh (channelFineCount m B))
    (partialFairPrimeTransition (auxiliaryPrimes B)
      (logarithmicCell B (groupedLower m (channelBlockCount m B))
        (groupedUpper m (channelBlockCount m B)))) f

open Classical in
theorem groupedManuscriptChannel_coarse_bound
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ A C T : ℝ, 0 ≤ A ∧ 0 < C ∧ 0 < T ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 → ∃ M L : ℝ≥0,
      ∀ m : ℕ, 0 < m → ∀ᶠ B : ℕ in atTop,
      ∀ f : (auxiliaryPrimes B → Bool) → ℝ,
      (∑ a : Fin m × Fin (channelBlockCount m B), channelMesh (channelFineCount m B) *
        (groupedManuscriptChannel m B f a -
          finiteResidueAverage (fun r => groupedManuscriptChannel m B f (a.1, r))) ^ 2) ≤
        coarseChannelError A C T M L θ B (channelMesh (channelFineCount m B)) (channelMesh m) (5 / 2) *
          ∑ x, fullPrimeMass (auxiliaryPrimes B) x * f x ^ 2 := by
  obtain ⟨A, C, T, hA, hC, hT, hbound⟩ := primeLogCoarse_from_published hSD hSW hM hMP
  refine ⟨A, C, T, hA, hC, hT, ?_⟩
  intro θ hθ hθmax
  obtain ⟨M, L, hbound⟩ := hbound θ hθ hθmax
  refine ⟨M, L, ?_⟩
  intro m hm
  filter_upwards [hbound, eventually_gt_atTop 0] with B hboundB hB
  intro f
  let k := channelBlockCount m B
  have hk : 0 < k := by
    have hn := channelFineCount_pos hm hB
    change 0 < m * k at hn
    by_contra h
    have hk0 : k = 0 := by omega
    simp [hk0] at hn
  let : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hh := hboundB (Fin m) (Fin k) (groupedLower m k) (groupedUpper m k)
    (groupedCells_disjoint hm hk) (groupedLower_ge m k)
    (fun a => (groupedUpper_le hm hk a).trans (by norm_num))
    (channelMesh (m * k)) (channelMesh m) (channelMesh_pos (Nat.mul_pos hm hk))
    (channelMesh_pos hm).le (grouped_width m k) (groupedLower_diameter hm hk) f
  rw [grouped_total_mass hm hk] at hh
  exact hh

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/MajorArcHistogramBound.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory

theorem logOscillatoryTest_continuous {w w' : ℝ → ℝ} (B N ω : ℝ)
    (hw : ∀ t, HasDerivAt w (w' t) t) :
    Continuous (logOscillatoryTest w B N ω) := by
  exact continuous_iff_continuousAt.mpr (fun x =>
    (hasDerivAt_logOscillatoryTest (ω := ω) (hw _)).continuousAt)


theorem majorArc_histogram_bound {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 1 ≤ B) {a b N M D ω : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (g : (auxiliaryPrimes B → Bool) → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (w w' : ℝ → ℝ) (hw : ∀ t, HasDerivAt w (w' t) t)
    (hwb : ∀ t, |w t| ≤ M) (hw'b : ∀ t, |w' t| ≤ D) :
    let J := histogramWindowCells (channelFineCount m B) (Real.log (a*N)/B) (Real.log (b*N)/B)
    let F := logOscillatoryTest w B N ω
    let L := (D+2*Real.pi*|ω| * M)*((B : ℝ)*(b*Real.exp 1))
    (∑ h : ZMod q, ‖unitResidueFourier
      (fun r => ∑ i ∈ J, manuscriptCellSum m B q g F i r) h -
        unitResidueFourier (fun r => ∑ i ∈ J, manuscriptCellApprox m B q g F i r) h‖^2) ≤
      ((q : ℝ)/(q.totient : ℝ))*((Real.log (b/a)+2)/B)*
        (L*channelMesh (channelFineCount m B))^2*
        (∑ i ∈ J, ∑ r : (ZMod q)ˣ,
          (channelMesh (channelFineCount m B)/(q.totient : ℝ))*
            manuscriptChannel m B q (fun _ => 1) (i,r)^2) := by
  classical
  dsimp only
  let J := histogramWindowCells (channelFineCount m B) (Real.log (a*N)/B) (Real.log (b*N)/B)
  let L := (D+2*Real.pi*|ω| * M)*((B : ℝ)*(b*Real.exp 1))
  have hBpos : 0 < B := by omega
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hb : 0 < b := ha.trans_le hab
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hbound := manuscript_histogram_fourier_error (q := q) hm hBpos J g hg
    (logOscillatoryTest w B N ω) hL
    (fun i _ => (logOscillatoryTest_continuous B N ω hw).intervalIntegrable _ _)
    (by
      intro i hi u hu v hv
      exact logOscillatoryTest_lipschitz hB0 hN hM hD hw
        (fun x hx => endpoint_histogram_window_scale hm hB hb hN hi hx) hwb hw'b hu hv)
  refine hbound.trans ?_
  have hφ : 0 ≤ (q : ℝ)/(q.totient : ℝ) := by positivity
  have hδ := (channelMesh_pos (channelFineCount_pos hm hBpos)).le
  have henergy : 0 ≤ ∑ i ∈ J, ∑ r : (ZMod q)ˣ,
      (channelMesh (channelFineCount m B)/(q.totient : ℝ))*
        manuscriptChannel m B q (fun _ => 1) (i,r)^2 := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro r _
    positivity
  apply mul_le_mul_of_nonneg_right _ henergy
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (endpoint_histogram_window_length hm hB ha hab hN) hφ

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/FiniteFourierKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap

theorem schwartz_phase_integrable (w : 𝓢(ℝ, ℝ)) (s : ℝ) :
    Integrable (fun ξ : ℝ => testFourierTransform w ξ*additivePhase (ξ*s)) :=
  (schwartz_testFourier_integrable w).mul_bdd
    (continuous_additivePhase.comp (continuous_id.mul_const s)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ξ => (norm_additivePhase (ξ*s)).le))

theorem finite_fourier_kernel {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (x : ι → ℝ) (y : κ → ℝ) (w : 𝓢(ℝ, ℝ)) :
    (∫ ξ : ℝ, testFourierTransform w ξ*(∑ i ∈ s, a i*additivePhase (ξ*x i))*
      (∑ j ∈ t, b j*additivePhase (-ξ*y j))) =
      ∑ i ∈ s, ∑ j ∈ t, (a i*b j)*(w (x i-y j) : ℂ) := by
  have hi (i : ι) (j : κ) : Integrable (fun ξ : ℝ =>
      (a i*b j)*(testFourierTransform w ξ*additivePhase (ξ*(x i-y j)))) :=
    (schwartz_phase_integrable w _).const_mul _
  have he : (fun ξ : ℝ => testFourierTransform w ξ*(∑ i ∈ s, a i*additivePhase (ξ*x i))*
      (∑ j ∈ t, b j*additivePhase (-ξ*y j))) =
      fun ξ => ∑ i ∈ s, ∑ j ∈ t,
        (a i*b j)*(testFourierTransform w ξ*additivePhase (ξ*(x i-y j))) := by
    funext ξ
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have hp : additivePhase (ξ*(x i-y j)) = additivePhase (ξ*x i)*additivePhase (-ξ*y j) := by
      rw [← additivePhase_add]
      congr 1
      ring
    rw [hp]
    ring
  rw [he,integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro j _
      rw [integral_const_mul,schwartz_testFourier_inversion]
    · exact fun j _ => hi i j
  · exact fun i _ => integrable_finsetSum _ (fun j _ => hi i j)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SampledKernelInversion.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap ArithmeticFunction.Moebius

theorem projected_residue_full_integral {j q : ℕ} [NeZero j] [NeZero q] [NeZero (j*q)]
    (W A B : ℝ → ℂ) :
    ((μ q : ℂ)/(q.totient : ℂ))*(∑ h : ZMod (j*q), if h.val.Coprime q then
      ∫ ξ : ℝ, W ξ*((ramanujanSum (j*q) h/((j*q).totient : ℂ))*A ξ)*
        ((ramanujanSum (j*q) (-h)/((j*q).totient : ℂ))*B ξ) else 0) =
      (((j : ℝ)/j.totient*singularSeriesCoefficient j q : ℝ) : ℂ)*
        ∫ ξ : ℝ, W ξ*A ξ*B ξ := by
  let I : ℂ := ∫ ξ : ℝ, W ξ*A ξ*B ξ
  have hi (h : ZMod (j*q)) :
      (∫ ξ : ℝ, W ξ*((ramanujanSum (j*q) h/((j*q).totient : ℂ))*A ξ)*
        ((ramanujanSum (j*q) (-h)/((j*q).totient : ℂ))*B ξ)) =
        ((ramanujanSum (j*q) h/((j*q).totient : ℂ))*I)*
          ((ramanujanSum (j*q) (-h)/((j*q).totient : ℂ))*1) := by
    have he : (fun ξ => W ξ*((ramanujanSum (j*q) h/((j*q).totient : ℂ))*A ξ)*
        ((ramanujanSum (j*q) (-h)/((j*q).totient : ℂ))*B ξ)) =
        fun ξ => ((ramanujanSum (j*q) h/((j*q).totient : ℂ))*
          (ramanujanSum (j*q) (-h)/((j*q).totient : ℂ)))*(W ξ*A ξ*B ξ) := by
      funext ξ
      ring
    rw [he,integral_const_mul]
    dsimp [I]
    ring
  simp_rw [hi]
  simpa only [mul_one,I] using projected_residue_kernel (j := j) (q := q) I 1

theorem sampledProjectedValue_fourier_inversion (m B d : ℕ) [NeZero d]
    (J K : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (a b : Fin (channelFineCount m B) → ℂ)
    (x y : Fin (channelFineCount m B) → ℝ) (w : 𝓢(ℝ,ℝ)) :
    (∫ ξ : ℝ, testFourierTransform w ξ*
      sampledProjectedValue m B d J g (fun i => a i*additivePhase (ξ*x i))*
      sampledProjectedValue m B d K h (fun i => b i*additivePhase (-ξ*y i))) =
      ∑ i ∈ J, ∑ k ∈ K,
        ((channelMesh (channelFineCount m B) : ℂ)*
          (finiteResidueAverage (fun r => manuscriptChannel m B d g (i,r)) : ℂ)*a i)*
        ((channelMesh (channelFineCount m B) : ℂ)*
          (finiteResidueAverage (fun r => manuscriptChannel m B d h (k,r)) : ℂ)*b k)*
        (w (x i-y k) : ℂ) := by
  simpa only [sampledProjectedValue,mul_assoc] using finite_fourier_kernel J K
    (fun i => (channelMesh (channelFineCount m B) : ℂ)*
      (finiteResidueAverage (fun r => manuscriptChannel m B d g (i,r)) : ℂ)*a i)
    (fun k => (channelMesh (channelFineCount m B) : ℂ)*
      (finiteResidueAverage (fun r => manuscriptChannel m B d h (k,r)) : ℂ)*b k) x y w


theorem sampledProjectedFourier_kernel (m B j q : ℕ) [NeZero j] [NeZero q] [NeZero (j*q)]
    (J K : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (a b : Fin (channelFineCount m B) → ℂ)
    (x y : Fin (channelFineCount m B) → ℝ) (w : 𝓢(ℝ,ℝ)) :
    ((μ q : ℂ)/(q.totient : ℂ))*(∑ r : ZMod (j*q), if r.val.Coprime q then
      ∫ ξ : ℝ, testFourierTransform w ξ*
        sampledProjectedFourier m B (j*q) J g (fun i => a i*additivePhase (ξ*x i)) r*
        sampledProjectedFourier m B (j*q) K h (fun i => b i*additivePhase (-ξ*y i)) (-r)
      else 0) =
      (((j : ℝ)/j.totient*singularSeriesCoefficient j q : ℝ) : ℂ)*
        ∑ i ∈ J, ∑ k ∈ K,
          ((channelMesh (channelFineCount m B) : ℂ)*
            (finiteResidueAverage (fun s => manuscriptChannel m B (j*q) g (i,s)) : ℂ)*a i)*
          ((channelMesh (channelFineCount m B) : ℂ)*
            (finiteResidueAverage (fun s => manuscriptChannel m B (j*q) h (k,s)) : ℂ)*b k)*
          (w (x i-y k) : ℂ) := by
  simp_rw [sampledProjectedFourier_eq]
  rw [projected_residue_full_integral,sampledProjectedValue_fourier_inversion]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/SampledMajorKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset MeasureTheory
open scoped SchwartzMap ArithmeticFunction.Moebius

noncomputable def sampledLogKernel (m B : ℕ)
    (J K : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (a b : Fin (channelFineCount m B) → ℂ)
    (x y : Fin (channelFineCount m B) → ℝ) (w : 𝓢(ℝ,ℝ)) : ℂ :=
  ∑ i ∈ J, ∑ k ∈ K, ((logCellSignedMass m B g i : ℂ)*a i)*
    ((logCellSignedMass m B h k : ℂ)*b k)*(w (x i-y k) : ℂ)

noncomputable def sampledMajorKernel (m B j Q : ℕ) [NeZero j]
    (J K : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (a b : Fin (channelFineCount m B) → ℂ)
    (x y : Fin (channelFineCount m B) → ℝ) (w : 𝓢(ℝ,ℝ)) : ℂ :=
  ∑ q ∈ positiveDenominators Q, ((μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))*
    (∑ r : ZMod (j*(q : ℕ)), if r.val.Coprime (q : ℕ) then
      ∫ ξ : ℝ, testFourierTransform w ξ*
        sampledProjectedFourier m B (j*(q : ℕ)) J g (fun i => a i*additivePhase (ξ*x i)) r*
        sampledProjectedFourier m B (j*(q : ℕ)) K h (fun i => b i*additivePhase (-ξ*y i)) (-r)
      else 0)

theorem sampledLogKernel_residue_weights {m B d : ℕ} [NeZero d]
    (hm : 0 < m) (hB : 0 < B) (hd : d ≤ auxiliaryCutoff B)
    (J K : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (a b : Fin (channelFineCount m B) → ℂ)
    (x y : Fin (channelFineCount m B) → ℝ) (w : 𝓢(ℝ,ℝ)) :
    (∑ i ∈ J, ∑ k ∈ K,
      ((channelMesh (channelFineCount m B) : ℂ)*
        (finiteResidueAverage (fun r => manuscriptChannel m B d g (i,r)) : ℂ)*a i)*
      ((channelMesh (channelFineCount m B) : ℂ)*
        (finiteResidueAverage (fun r => manuscriptChannel m B d h (k,r)) : ℂ)*b k)*
      (w (x i-y k) : ℂ)) = sampledLogKernel m B J K g h a b x y w := by
  unfold sampledLogKernel
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  rw [← Complex.ofReal_mul,manuscript_residue_average_mass hm hB hd,
    ← Complex.ofReal_mul,manuscript_residue_average_mass hm hB hd]

theorem sampledMajorKernel_eq {m B j Q : ℕ} [NeZero j]
    (hm : 0 < m) (hB : 0 < B) (hcut : j*Q ≤ auxiliaryCutoff B)
    (J K : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (a b : Fin (channelFineCount m B) → ℂ)
    (x y : Fin (channelFineCount m B) → ℝ) (w : 𝓢(ℝ,ℝ)) :
    sampledMajorKernel m B j Q J K g h a b x y w =
      (((j : ℝ)/j.totient*(∑ q ∈ positiveDenominators Q,
        singularSeriesCoefficient j (q : ℕ)) : ℝ) : ℂ)*
        sampledLogKernel m B J K g h a b x y w := by
  unfold sampledMajorKernel
  have he (q : ℕ+) (hq : q ∈ positiveDenominators Q) :
      ((μ (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))*(∑ r : ZMod (j*(q : ℕ)),
        if r.val.Coprime (q : ℕ) then
          ∫ ξ : ℝ, testFourierTransform w ξ*
            sampledProjectedFourier m B (j*(q : ℕ)) J g (fun i => a i*additivePhase (ξ*x i)) r*
            sampledProjectedFourier m B (j*(q : ℕ)) K h (fun i => b i*additivePhase (-ξ*y i)) (-r)
        else 0) =
      (((j : ℝ)/j.totient*singularSeriesCoefficient j (q : ℕ) : ℝ) : ℂ)*
        sampledLogKernel m B J K g h a b x y w := by
    have hd : j*(q : ℕ) ≤ auxiliaryCutoff B :=
      (Nat.mul_le_mul_left j ((mem_positiveDenominators Q q).mp hq)).trans hcut
    exact (sampledProjectedFourier_kernel m B j (q : ℕ) J K g h a b x y w).trans
      (congrArg (fun z : ℂ =>
        (((j : ℝ)/j.totient*singularSeriesCoefficient j (q : ℕ) : ℝ) : ℂ)*z)
        (sampledLogKernel_residue_weights hm hB hd J K g h a b x y w))
  rw [sum_congr rfl he]
  push_cast
  rw [mul_sum,sum_mul]

theorem sampledMajorKernel_singularSeries_error
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {m B j Q : ℕ} [NeZero j]
    (hm : 0 < m) (hB : 0 < B) (hcut : j*Q ≤ auxiliaryCutoff B)
    (J K : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ)
    (a b : Fin (channelFineCount m B) → ℂ)
    (x y : Fin (channelFineCount m B) → ℝ) (w : 𝓢(ℝ,ℝ)) :
    ‖sampledMajorKernel m B j Q J K g h a b x y w-
      (singularSeries j : ℂ)*sampledLogKernel m B J K g h a b x y w‖ ≤
      ((j : ℝ)/j.totient)*singularSeriesTail (Q+1)*
        ‖sampledLogKernel m B J K g h a b x y w‖ := by
  rw [sampledMajorKernel_eq hm hB hcut,← sub_mul,norm_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (singularSeries_positive_truncation_error hMP j Q)
    (norm_nonneg _)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/LogSampledKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open scoped SchwartzMap

noncomputable def sampledEndpointKernel (m B j Q : ℕ) [NeZero j]
    (J : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ : ℝ → ℝ)
    (N β : ℝ) (w : 𝓢(ℝ,ℝ)) : ℂ :=
  sampledMajorKernel m B j Q J J g h
    (fun i => (w₁ (Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/N) : ℂ))
    (fun i => (w₂ (Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/N) : ℂ))
    (fun i => β*(Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/N))
    (fun i => β*(Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/N)) w

theorem logOscillatoryTest_sample_phase (w : ℝ → ℝ) (B N β ξ x : ℝ) :
    logOscillatoryTest w B N (β*ξ) x =
      (w (Real.exp (B*x)/N) : ℂ)*additivePhase (ξ*(β*(Real.exp (B*x)/N))) := by
  unfold logOscillatoryTest oscillatoryTest
  congr 2
  ring

theorem sampledEndpointKernel_eq (m B j Q : ℕ) [NeZero j]
    (J : Finset (Fin (channelFineCount m B)))
    (g h : (auxiliaryPrimes B → Bool) → ℝ) (w₁ w₂ : ℝ → ℝ)
    (N β : ℝ) (w : 𝓢(ℝ,ℝ)) :
    sampledEndpointKernel m B j Q J g h w₁ w₂ N β w =
      ∑ q ∈ positiveDenominators Q, ((ArithmeticFunction.moebius (q : ℕ) : ℂ)/((q : ℕ).totient : ℂ))*
        (∑ r : ZMod (j*(q : ℕ)), if r.val.Coprime (q : ℕ) then
          ∫ ξ : ℝ, testFourierTransform w ξ*
            (sampledProjectedFourier m B (j*(q : ℕ)) J g
              (fun i => logOscillatoryTest w₁ B N (β*ξ) (channelLower (channelFineCount m B) i)) r*
            sampledProjectedFourier m B (j*(q : ℕ)) J h
              (fun i => logOscillatoryTest w₂ B N (-β*ξ) (channelLower (channelFineCount m B) i)) (-r)) else 0) := by
  have hp (ξ : ℝ) :
      (fun i : Fin (channelFineCount m B) =>
        (w₁ (Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/N) : ℂ)*
          additivePhase (ξ*(β*(Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/N)))) =
      fun i => logOscillatoryTest w₁ B N (β*ξ) (channelLower (channelFineCount m B) i) := by
    funext i
    exact (logOscillatoryTest_sample_phase w₁ B N β ξ _).symm
  have hn (ξ : ℝ) :
      (fun i : Fin (channelFineCount m B) =>
        (w₂ (Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/N) : ℂ)*
          additivePhase (-ξ*(β*(Real.exp ((B : ℝ)*channelLower (channelFineCount m B) i)/N)))) =
      fun i => logOscillatoryTest w₂ B N (-β*ξ) (channelLower (channelFineCount m B) i) := by
    funext i
    unfold logOscillatoryTest oscillatoryTest
    congr 2
    ring
  unfold sampledEndpointKernel sampledMajorKernel
  simp only [hp,hn,mul_assoc]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/FineGridKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset

theorem fineGridKernel_row_bound {n : ℕ} (hn : 0 < n)
    (K : Fin n → Fin n → ℝ) {B C M : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hmesh : B*channelMesh n ≤ 1)
    (hK : ∀ i j, |K i j| ≤ M*B)
    (hsupp : ∀ i j, K i j ≠ 0 →
      |channelLower n i-channelLower n j| ≤ C/B) (i : Fin n) :
    (∑ j, channelMesh n*|K i j|) ≤ 2*M*(C+1) := by
  classical
  let J := histogramWindowCells n (channelLower n i-C/B) (channelLower n i+C/B)
  have hr : 0 ≤ C/B := div_nonneg hC hB.le
  have hlen := histogramWindowCells_length hn (show channelLower n i-C/B ≤
    channelLower n i+C/B by linarith)
  have he : (∑ j, channelMesh n*|K i j|) = ∑ j ∈ J, channelMesh n*|K i j| := by
    apply Eq.symm
    apply sum_subset (subset_univ J)
    intro j _ hj
    have hk : K i j = 0 := by
      by_contra hk
      have hb := abs_le.mp (hsupp i j hk)
      have hw := channel_width n j
      apply hj
      simp only [J,histogramWindowCells,mem_filter,mem_univ,true_and]
      constructor <;> linarith [channelMesh_pos hn]
    simp [hk]
  rw [he]
  calc
    _ ≤ ∑ _j ∈ J, channelMesh n*(M*B) :=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hK i j) (channelMesh_pos hn).le)
    _ = ((J.card : ℝ)*channelMesh n)*(M*B) := by
      rw [sum_const,nsmul_eq_mul]
      ring
    _ ≤ (2*(C/B)+2*channelMesh n)*(M*B) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hM hB.le)
      exact hlen.trans_eq (by ring)
    _ = 2*M*(C+B*channelMesh n) := by field_simp
    _ ≤ 2*M*(C+1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem fineGridKernel_schur {n : ℕ} (hn : 0 < n)
    (K : Fin n → Fin n → ℝ) {B C M : ℝ}
    (hB : 0 < B) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hmesh : B*channelMesh n ≤ 1)
    (hK : ∀ i j, |K i j| ≤ M*B)
    (hsupp : ∀ i j, K i j ≠ 0 →
      |channelLower n i-channelLower n j| ≤ C/B) :
    (∀ i, (∑ j, channelMesh n*|K i j|) ≤ 2*M*(C+1)) ∧
    (∀ j, (∑ i, channelMesh n*|K i j|) ≤ 2*M*(C+1)) := by
  refine ⟨fineGridKernel_row_bound hn K hB hC hM hmesh hK hsupp,?_⟩
  apply fineGridKernel_row_bound hn (fun i j => K j i) hB hC hM hmesh (fun i j => hK j i)
  intro i j hij
  simpa only [abs_sub_comm] using hsupp j i hij

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/HistogramConjugation.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset
open scoped ComplexConjugate

theorem logOscillatoryTest_conj (w : ℝ → ℝ) (B N ω x : ℝ) :
    conj (logOscillatoryTest w B N ω x) = logOscillatoryTest w B N (-ω) x := by
  unfold logOscillatoryTest oscillatoryTest
  rw [map_mul,Complex.conj_ofReal,additivePhase_conj]
  congr 2
  ring

theorem manuscriptCellSum_conj (m B q : ℕ) [NeZero q]
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ)
    (i : Fin (channelFineCount m B)) (r : (ZMod q)ˣ) :
    conj (manuscriptCellSum m B q g F i r) =
      manuscriptCellSum m B q g (fun x => conj (F x)) i r := by
  classical
  unfold manuscriptCellSum
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  split_ifs <;> simp only [map_mul,Complex.conj_ofReal,map_zero]

theorem manuscriptFourier_conj (m B q : ℕ) [NeZero q]
    (J : Finset (Fin (channelFineCount m B)))
    (g : (auxiliaryPrimes B → Bool) → ℝ) (F : ℝ → ℂ) (h : ZMod q) :
    conj (manuscriptFourier m B q J g F h) =
      manuscriptFourier m B q J g (fun x => conj (F x)) (-h) := by
  unfold manuscriptFourier unitResidueFourier
  rw [map_sum]
  apply sum_congr rfl
  intro r _
  rw [map_mul,stdAddChar_conj,map_sum]
  simp only [neg_mul,manuscriptCellSum_conj]

theorem endpointFourierSum_histogram_neg {m B q : ℕ} [NeZero q]
    (hm : 0 < m) (hB : 0 < B) (hcut : q ≤ auxiliaryCutoff B)
    {a b N : ℝ} (ha : 0 < a) (hab : a ≤ b) (hN : 0 < N)
    (g : (auxiliaryPrimes B → Bool) → ℝ) (w : ℝ → ℝ)
    (hsupp : ∀ x, x ≤ a ∨ b < x → w x = 0)
    (hlog : ∀ k ∈ primeSplitProductSupport (auxiliaryPrimes B), w (k/N) ≠ 0 →
      Real.log k/B ∈ Set.Ioc (1/2 : ℝ) 3)
    (h : ZMod q) (ν : ℝ) :
    endpointFourierSum B a b N (subsetSiteTest (auxiliaryPrimes B) g) w (-(h.val/(q : ℝ)+ν)) =
      manuscriptFourier m B q
        (histogramWindowCells (channelFineCount m B) (Real.log (a*N)/B) (Real.log (b*N)/B))
        g (logOscillatoryTest w B N (-(ν*N))) (-h) := by
  change finiteAdditiveSum _ _ (-(h.val/(q : ℝ)+ν)) = _
  rw [finiteAdditiveSum_neg_real]
  change conj (endpointFourierSum B a b N (subsetSiteTest (auxiliaryPrimes B) g) w _) = _
  rw [endpointFourierSum_histogram hm hB hcut ha hab hN g w hsupp hlog h ν,
    manuscriptFourier_conj]
  simp_rw [logOscillatoryTest_conj]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Probability/GraphResidueNormalization.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Finset Filter
open scoped Topology

theorem graph_selected_odds_bound :
    ∀ᶠ B : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ auxiliaryPrimes B →
      (∏ p ∈ S, p : ℕ) ≤ Real.exp (10*(B : ℝ)) →
      (∏ p ∈ S, (1-(1/2 : ℝ)/p)⁻¹) ≤ Real.exp 1 := by
  have ht : Tendsto (fun B : ℕ => (20/Real.log 2)*
      ((B : ℝ)/(auxiliaryCutoff B : ℝ))) atTop (𝓝 0) := by
    have h := ((polynomial_div_primeCutoff_tendsto_zero (k := 1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (20/Real.log 2)
    simpa only [Function.comp_def, auxiliaryCutoff, Nat.cast_pow, pow_one, mul_zero] using h
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop 1] with B hsmall hB
  intro S hS hn
  have hP : (0 : ℝ) < auxiliaryCutoff B := by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => auxiliaryPrimes_prime B p (hS hp)
  have hcut : ∀ p ∈ S, (auxiliaryCutoff B : ℝ) ≤ p :=
    fun p hp => (mem_filter.mp (hS hp)).2.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (S.card : ℝ) ≤ 10*B/Real.log 2 := by
    apply (le_div_iff₀ hlog2).mpr
    refine (selectedPrime_card_log_bound S hprime).trans ?_
    have hn0 : (0 : ℝ) < (∏ p ∈ S, p : ℕ) := by
      exact_mod_cast prod_pos (fun p hp => (hprime p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  apply (inverseSelectedPrimeOdds_le hP (by norm_num) (by norm_num) S hprime hcut).trans
  apply Real.exp_le_exp.mpr
  calc
    2*(S.card : ℝ)/auxiliaryCutoff B ≤ 2*(10*B/Real.log 2)/auxiliaryCutoff B :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by norm_num)) hP.le
    _ = (20/Real.log 2)*((B : ℝ)/auxiliaryCutoff B) := by ring
    _ ≤ 1 := hsmall.le

theorem three_root_product_le_half_cube (G : Finset ℕ)
    (hG : ∀ p ∈ G, p.Prime) :
    (∏ p ∈ G, (1-3/(2*(p : ℝ)))) ≤ (primeNormalizer G (1/2))^3 := by
  unfold primeNormalizer
  rw [← prod_pow]
  apply Finset.prod_le_prod₀
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hG p hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have h : (3 : ℝ)/(2*p) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hG p hp).two_le
    have hx : 0 ≤ (1/2 : ℝ)/p := by positivity
    have hx1 : (1/2 : ℝ)/p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hh := mul_nonneg (sq_nonneg ((1/2 : ℝ)/p)) (show 0 ≤ 3-(1/2 : ℝ)/p by linarith)
    have he : (3 : ℝ)/(2*p) = 3*((1/2 : ℝ)/p) := by ring
    rw [he]
    nlinarith

theorem primeNormalizer_sdiff {P S : Finset ℕ} (hS : S ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) :
    primeNormalizer (P\S) (1/2) = primeNormalizer P (1/2) *
      ∏ p ∈ S, (1-(1/2 : ℝ)/p)⁻¹ := by
  have hp (p : ℕ) (hp : p ∈ S) : (1-(1/2 : ℝ)/p) ≠ 0 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p (hS hp)).two_le
    have hd : (1/2 : ℝ)/p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  unfold primeNormalizer
  rw [← prod_sdiff hS (f := fun p : ℕ => 1-(1/2 : ℝ)/p), prod_inv_distrib]
  rw [mul_assoc, mul_inv_cancel₀ (prod_ne_zero_iff.mpr hp), mul_one]


theorem graph_three_root_normalization
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop,
      ∀ S : Finset ℕ, S ⊆ auxiliaryPrimes B →
      (∏ p ∈ S, p : ℕ) ≤ Real.exp (10*(B : ℝ)) →
      (auxiliaryRatio B^(1/2 : ℝ))^3 *
        (∏ p ∈ auxiliaryPrimes B\S, (1-3/(2*(p : ℝ)))) ≤ K := by
  let C : ℝ := (4 : ℝ)^(-(1/2 : ℝ))+1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨(C*Real.exp 1)^3, by positivity, ?_⟩
  have ht := auxiliary_primeNormalizer_tendsto hM (z := 1/2) (by norm_num) (by norm_num)
  filter_upwards [graph_selected_odds_bound,
    ht.eventually (Iio_mem_nhds (show (4 : ℝ)^(-(1/2 : ℝ)) < C by dsimp [C]; linarith)),
    eventually_gt_atTop 1] with B hS hnorm hB
  intro S hSP hprod
  have hR := (auxiliaryRatio_pos hB).le
  have hq := (primeNormalizer_bounds (auxiliaryPrimes B) (auxiliaryPrimes_prime B)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)).1
  have hsmall : primeNormalizer (auxiliaryPrimes B\S) (1/2) *
      auxiliaryRatio B^(1/2 : ℝ) ≤ C*Real.exp 1 := by
    rw [primeNormalizer_sdiff hSP (auxiliaryPrimes_prime B), mul_right_comm]
    exact mul_le_mul hnorm.le (hS S hSP hprod)
      (prod_nonneg (fun p hp => by
        have hp0 := (primeNormalizer_bounds {p} (by simpa using auxiliaryPrimes_prime B p (hSP hp))
          (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)).1
        simpa only [primeNormalizer, prod_singleton] using inv_nonneg.mpr hp0)) hC.le
  calc
    _ ≤ (auxiliaryRatio B^(1/2 : ℝ))^3 *
        (primeNormalizer (auxiliaryPrimes B\S) (1/2))^3 :=
      mul_le_mul_of_nonneg_left (three_root_product_le_half_cube _
        (fun p hp => auxiliaryPrimes_prime B p (mem_sdiff.mp hp).1)) (by positivity)
    _ = (primeNormalizer (auxiliaryPrimes B\S) (1/2)*
        auxiliaryRatio B^(1/2 : ℝ))^3 := by ring
    _ ≤ (C*Real.exp 1)^3 := pow_le_pow_left₀
      (mul_nonneg (primeNormalizer_bounds _
        (fun p hp => auxiliaryPrimes_prime B p (mem_sdiff.mp hp).1)
        (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) ≤ 1)).1
        (Real.rpow_nonneg hR _)) hsmall 3

end JointDickman

end OAI

end
