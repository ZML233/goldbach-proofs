import Conjectures.BenGreen.BinaryStepCount.Pack004
import Conjectures.BenGreen.BinaryStepCount.Pack008
import Conjectures.BenGreen.BinaryStepCount.Pack018
import Conjectures.BenGreen.BinaryStepCount.Pack051
import Conjectures.BenGreen.BinaryStepCount.Pack052
import Conjectures.BenGreen.BinaryStepCount.Pack055
import Conjectures.BenGreen.BinaryStepCount.Pack062
import Conjectures.BenGreen.BinaryStepCount.Pack064

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/HybridUltralimitDiagonal.lean
section
open Filter
open scoped Topology
namespace Green17.PhaseHaar

 
theorem tendsto_of_eventually_approx_cutoffs {I X : Type*} [PseudoMetricSpace X]
    (U : Filter I) (orig : I → X) (hybr : ℕ → I → X) (lim : ℕ → X) (L : X)
    (ε : ℕ → ℝ) (hzero : Tendsto ε atTop (𝓝 0))
    (hlim : Tendsto lim atTop (𝓝 L))
    (hhybr : ∀ n, Tendsto (hybr n) U (𝓝 (lim n)))
    (herr : ∀ n, ∀ᶠ i in U, dist (orig i) (hybr n i) ≤ ε n) :
    Tendsto orig U (𝓝 L) := by
  apply Metric.tendsto_nhds.2
  intro δ hδ
  have h₁ : ∀ᶠ n in atTop, ε n < δ/3 := hzero.eventually (gt_mem_nhds (by positivity))
  have h₂ := (Metric.tendsto_nhds.1 hlim) (δ/3) (by positivity)
  obtain ⟨n,hε,hL⟩ := (h₁.and h₂).exists
  filter_upwards [herr n,(Metric.tendsto_nhds.1 (hhybr n)) (δ/3) (by positivity)] with i he hh
  have hh' := dist_triangle (orig i) (hybr n i) L
  have hL' := dist_triangle (hybr n i) (lim n) L
  linarith

end Green17.PhaseHaar
end

-- Green17/HybridCauchyDiagonal.lean
section
open Filter
open scoped Topology
namespace Green17.PhaseHaar

 
theorem exists_tendsto_of_approx_cutoffs {I X : Type*}
    [PseudoMetricSpace X] [CompleteSpace X] (U : Filter I) [U.NeBot]
    (orig : I → X) (hybr : ℕ → I → X) (lim : ℕ → X)
    (ε : ℕ → ℝ) (hzero : Tendsto ε atTop (𝓝 0))
    (hhybr : ∀ n, Tendsto (hybr n) U (𝓝 (lim n)))
    (herr : ∀ n, ∀ᶠ i in U, dist (orig i) (hybr n i) ≤ ε n) :
    ∃ L, Tendsto lim atTop (𝓝 L) ∧ Tendsto orig U (𝓝 L) := by
  have hdist (n m : ℕ) : dist (lim n) (lim m) ≤ ε n + ε m := by
    apply le_of_tendsto ((hhybr n).dist (hhybr m))
    filter_upwards [herr n,herr m] with i hn hm
    rw [dist_comm] at hn
    exact (dist_triangle (hybr n i) (orig i) (hybr m i)).trans (add_le_add hn hm)
  have hc : CauchySeq lim := by
    apply Metric.cauchySeq_iff.2
    intro δ hδ
    obtain ⟨N,hN⟩ := (eventually_atTop.1
      (hzero.eventually (gt_mem_nhds (show 0 < δ/2 by positivity))))
    exact ⟨N,fun n hn m hm => (hdist n m).trans_lt (by linarith [hN n hn,hN m hm])⟩
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨L,hL,tendsto_of_eventually_approx_cutoffs U orig hybr lim L ε hzero hL hhybr herr⟩

end Green17.PhaseHaar
end

-- Green17/PhaseHybridTelescope.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

 
theorem jointHybrid_replace_one (L R : Fin (n+1) → Bool) (i : Fin (n+1))
    (hL : L i = false) (hR : R i = true)
    (hs : ∀ k, k ≠ i → L k = R k)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    ‖jointHybridPhaseValue L c - jointHybridPhaseValue R c‖ ≤
      (216*36^(2*d):ℝ) *
        ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i) := by
  let τ := Equiv.swap (0 : Fin (n+1)) i
  have ht : τ 0 = i := Equiv.swap_apply_left _ _
  have hout (k : Fin n) : τ k.succ ≠ i := by
    intro h
    exact (Fin.succ_ne_zero k) (τ.injective (h.trans ht.symm))
  let r : Fin n → Bool := fun k => L (τ k.succ)
  have hl : L ∘ τ = headHybridFlags false r := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · change L (τ 0) = false
      rw [ht, hL]
    · rfl
  have hr : R ∘ τ = headHybridFlags true r := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · change R (τ 0) = true
      rw [ht, hR]
    · exact (hs _ (hout k)).symm
  have hh := jointHybrid_replace_head r (fun j => reindexPhaseCoefficients τ (c j)) d
    (fun j k hk => hc j (k ∘ τ.symm) (by rwa [varyingDegree_phasePerm]))
  rw [← hl, ← hr, jointHybridPhaseValue_phasePerm, jointHybridPhaseValue_phasePerm] at hh
  have hI (j : Fin 3) : modeInfluence (reindexPhaseCoefficients τ (c j)) 0 = modeInfluence (c j) i := by
    rw [modeInfluence_phasePerm, ht]
  simpa only [hI] using hh

def hybridPrefixFlags (m p : ℕ) (i : Fin m) : Bool :=
  decide (i.val < p)

 
theorem jointHybrid_replace_all
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    ‖jointHybridPhaseValue (fun _ => true) c - jointHybridPhaseValue (fun _ => false) c‖ ≤
      (216*36^(2*d):ℝ) *
        ∑ i, ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i) := by
  let F (p : ℕ) := jointHybridPhaseValue (hybridPrefixFlags (n+1) p) c
  let C : ℝ := 216*36^(2*d)
  let E : Fin (n+1) → ℝ := fun i => ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i)
  let Err (p : ℕ) := if h : p < n+1 then C * E ⟨p,h⟩ else 0
  have hh (p : ℕ) (hp : p < n+1) : ‖F (p+1) - F p‖ ≤ Err p := by
    let i : Fin (n+1) := ⟨p,hp⟩
    have h0 : hybridPrefixFlags (n+1) p i = false := by simp [hybridPrefixFlags,i]
    have h1 : hybridPrefixFlags (n+1) (p+1) i = true := by simp [hybridPrefixFlags,i]
    have hsame (k : Fin (n+1)) (hk : k ≠ i) :
        hybridPrefixFlags (n+1) p k = hybridPrefixFlags (n+1) (p+1) k := by
      have hkn : k.val ≠ p := fun h => hk (Fin.ext h)
      have he : (k.val < p) ↔ (k.val < p+1) := by omega
      simp only [hybridPrefixFlags, he]
    have hv := jointHybrid_replace_one (hybridPrefixFlags (n+1) p)
      (hybridPrefixFlags (n+1) (p+1)) i h0 h1 hsame c d hc
    rw [show Err p = C*E i from dif_pos hp, norm_sub_rev]
    exact hv
  have ht := finite_hybrid_telescope F Err (n+1) hh
  have hend0 : hybridPrefixFlags (n+1) 0 = (fun _ => false) := by funext i; simp [hybridPrefixFlags]
  have hend1 : hybridPrefixFlags (n+1) (n+1) = (fun _ => true) := by
    funext i
    simp [hybridPrefixFlags, i.isLt]
  have hsum : (∑ p ∈ Finset.range (n+1), Err p) = C * ∑ i, E i := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact dif_pos i.isLt
  rw [hsum] at ht
  simpa only [F,hend0,hend1,C,E] using ht

end Green17.PhaseHaar
end

-- Green17/PhaseHybridSelective.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17

variable {n : ℕ}

 
theorem jointHybrid_replace_selective (L R : Fin (n+1) → Bool)
    (hmono : ∀ i, L i = true → R i = true)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0) :
    ‖jointHybridPhaseValue R c - jointHybridPhaseValue L c‖ ≤
      (216*36^(2*d):ℝ) * ∑ i,
        if L i = R i then 0 else
          ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i) := by
  let b (p : ℕ) (i : Fin (n+1)) := if i.val < p then R i else L i
  let F (p : ℕ) := jointHybridPhaseValue (b p) c
  let C : ℝ := 216*36^(2*d)
  let E : Fin (n+1) → ℝ := fun i =>
    if L i = R i then 0 else ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i)
  let Err (p : ℕ) := if h : p < n+1 then C * E ⟨p,h⟩ else 0
  have hh (p : ℕ) (hp : p < n+1) : ‖F (p+1) - F p‖ ≤ Err p := by
    let i : Fin (n+1) := ⟨p,hp⟩
    have hb0 : b p i = L i := by simp [b,i]
    have hb1 : b (p+1) i = R i := by simp [b,i]
    have hs (k : Fin (n+1)) (hk : k ≠ i) : b p k = b (p+1) k := by
      have hkn : k.val ≠ p := fun h => hk (Fin.ext h)
      have he : (k.val < p) ↔ (k.val < p+1) := by omega
      simp only [b, he]
    rw [show Err p = C*E i from dite_eq_left hp]
    by_cases h : L i = R i
    · have heq : b p = b (p+1) := by
        funext k
        by_cases hki : k = i
        · subst k
          rw [hb0,hb1,h]
        · exact hs k hki
      simp [F,heq,E,h]
    · have hl : L i = false := by
        cases hL : L i
        · rfl
        · exact False.elim (h (hL.trans (hmono i hL).symm))
      have hr : R i = true := by
        cases hR : R i
        · exact False.elim (h (hl.trans hR.symm))
        · rfl
      have hv := jointHybrid_replace_one (b p) (b (p+1)) i (hb0.trans hl)
        (hb1.trans hr) hs c d hc
      rw [norm_sub_rev]
      simpa only [F,C,E,if_neg h] using hv
  have ht := finite_hybrid_telescope F Err (n+1) hh
  have hend0 : b 0 = L := by funext i; simp [b]
  have hend1 : b (n+1) = R := by funext i; simp [b, i.isLt]
  have hsum : (∑ p ∈ Finset.range (n+1), Err p) = C * ∑ i, E i := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact dite_eq_left i.isLt
  rw [hsum] at ht
  simpa only [F,hend0,hend1,C,E] using ht

 
theorem jointHybrid_replace_selective_maxInfluence
    (L R : Fin (n+1) → Bool) (hmono : ∀ i, L i = true → R i = true)
    (c : Fin 3 → (Fin (n+1) → Fin 3) → ℝ) (d : ℕ)
    (hc : ∀ j k, d < varyingDegree k → c j k = 0)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmax : ∀ i, L i ≠ R i → ∀ j, modeInfluence (c j) i ≤ δ) :
    ‖jointHybridPhaseValue R c - jointHybridPhaseValue L c‖ ≤
      (216*36^(2*d):ℝ) * Real.sqrt δ * (d : ℝ) * ∑ j, ∑ k, (c j k)^2 := by
  refine (jointHybrid_replace_selective L R hmono c d hc).trans ?_
  let C : ℝ := 216*36^(2*d)
  let H : Fin (n+1) → ℝ := fun i => ∑ j, modeInfluence (c j) i
  have hC : 0 ≤ C := by positivity
  have hstep (i : Fin (n+1)) :
      (if L i = R i then 0 else
        ∑ j, modeInfluence (c j) i * Real.sqrt (modeInfluence (c j) i)) ≤
      Real.sqrt δ * H i := by
    by_cases h : L i = R i
    · rw [if_pos h]
      exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun j _ => modeInfluence_nonneg _ _)
    · rw [if_neg h]
      dsimp [H]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [mul_comm (Real.sqrt δ)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmax i h j)) (modeInfluence_nonneg _ _)
  have hbudget : ∑ i, H i ≤ (d : ℝ) * ∑ j, ∑ k, (c j k)^2 := by
    dsimp [H]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => sum_modeInfluence_le (c j) d (hc j)
  calc
    _ ≤ C * ∑ i, Real.sqrt δ * H i :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hstep i) hC
    _ = C * (Real.sqrt δ * ∑ i, H i) := by
      exact congrArg (fun t : ℝ => C*t) (Finset.mul_sum Finset.univ H (Real.sqrt δ)).symm
    _ ≤ C * (Real.sqrt δ * ((d : ℝ) * ∑ j, ∑ k, (c j k)^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbudget (Real.sqrt_nonneg _)) hC
    _ = _ := by dsimp [C]; ring

end Green17.PhaseHaar
end

-- Green17/PhysicalPrefixGlobalWeak.lean
section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

set_option maxHeartbeats 1000000 in

 
theorem exists_physicalPrefix_globalWeak
    (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let p (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (p m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (p m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (complementRoleCoordinates (physicalPrefixPhaseIndex r).1
        (physicalPrefixPhaseIndex r).2.2) (ν : Measure (ℕ → ℝ)))) ∧
      ∀ (m : ℕ) (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ),
        let e : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
        let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
        let role (j : s) := j.val.2
        Tendsto (fun i => ∫ a, ∫ x, smoothPhase t
          (∑ j : s, β j * physicalTernaryPrefixPolynomial N a (role j) (c j.val.1 i) x)
          ∂std (FullAtomSpace N i) ∂μ) (U : Filter ℕ)
          (𝓝 (∫ a, ∫ x, physicalPrefixWeakTest role β t a
            (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (e j)) x)
            ∂(ν : Measure (ℕ → ℝ)) ∂μ)) := by
  classical
  let b (r : ℕ) := (Nat.unpair r).1
  obtain ⟨F,ν,Z,hν,hSupp,hL⟩ := physicalSlices_jointPhase_limit N (c ∘ b)
    physicalPrefixCoeffHead (d ∘ b) hN U hU (R ∘ b) (fun r => hR0 (b r))
    (fun r i => hR (b r) i) physicalPrefixPhaseIndex
  refine ⟨F,ν,Z,hν,hSupp,?_⟩
  intro m s β t
  let g := Function.Embedding.subtype (· ∈ s)
  let e : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect g
  let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
  let role (j : s) := j.val.2
  have h := physicalPrefix_integral_tendsto N (c ∘ b) physicalPrefixCoeffHead (d ∘ b) U
    ((tendsto_atTop.1 hGrow) m) (fun r i w => hd (b r) i w) (R ∘ b) (fun r => hR0 (b r))
    (fun r i => hR (b r) i) physicalPrefixPhaseIndex ν Z (fun s γ => hL s γ 1)
    e (fun j h => physicalPrefixCoeffIndex j.val.1 h)
    (fun j : s => physicalPrefixCoeffIndex j.val.1 (fun _ : Fin m => 0)) role β t
    (fun j h => physicalPrefixSelect_decode g j h)
    (fun j h i => by simp only [Function.comp_apply,b,physicalPrefixCoeffIndex_base])
    (fun j h => physicalPrefixCoeffIndex_head j.val.1 h)
  simpa only [Function.comp_apply,b,physicalPrefixCoeffIndex_base] using h

end Green17.PhaseHaar
end

-- Green17/JointHybridPrefixGlobalWeak.lean
section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

set_option maxHeartbeats 1000000 in

 
theorem exists_jointHybridPrefix_globalWeak
    (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let p (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (p m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (p m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (complementRoleCoordinates (physicalPrefixPhaseIndex r).1
        (physicalPrefixPhaseIndex r).2.2) (ν : Measure (ℕ → ℝ)))) ∧
      ∀ (m : ℕ) (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ),
        let e : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
        let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
        let role (j : s) := j.val.2
        Tendsto (fun i => ∫ x, smoothPhase t
          (∑ j : s, β j * jointHybridPolynomial (physicalPrefixMask N m)
            (role j) (c j.val.1 i) x)
          ∂jointHybridLaw (physicalPrefixMask N m)) (U : Filter ℕ)
          (𝓝 (∫ a, ∫ x, physicalPrefixWeakTest role β t a
            (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (e j)) x)
            ∂(ν : Measure (ℕ → ℝ)) ∂μ)) := by
  classical
  obtain ⟨F,ν,Z,hν,hSupp,hW⟩ := exists_physicalPrefix_globalWeak N hN U hU hGrow c d hd R hR0 hR
  refine ⟨F,ν,Z,hν,hSupp,?_⟩
  intro m s β t
  apply (hW m s β t).congr'
  filter_upwards [(tendsto_atTop.1 hGrow) m] with i hi
  exact (physicalPrefixExpectation_eq N hi (fun j : s => c j.val.1 i)
    (fun j : s => j.val.2) β t).symm

end Green17.PhaseHaar
end

-- Green17/CoherentTernaryPrefixWeak.lean
section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

def globalComplementOnlyCode : ℕ ↪ ℕ :=
  ⟨fun n => 2*n,fun a b h => by change 2*a = 2*b at h; omega⟩

theorem globalJointTestDecode_complementOnly (n : ℕ) :
    globalJointTestDecode (globalComplementOnlyCode n) = .inl (physicalPrefixPhaseIndex n) := by
  change (Encodable.decodeSum (2*n)).getD _ = _
  rw [Encodable.decodeSum]
  have h : Nat.bodd (2*n) = false := by rw [Nat.mul_comm]; simp [Nat.bodd]
  rw [h,Nat.div2_val]
  have h' : 2*n/2 = n := by omega
  rw [h']
  unfold physicalPrefixPhaseIndex
  change ((Encodable.decode (α := ℕ × ℕ × Fin 3) n).map
    (Sum.inl : ℕ × ℕ × Fin 3 → GlobalJointTest)).getD (.inl (0,0,0)) = _
  cases (Encodable.decode (α := ℕ × ℕ × Fin 3) n) <;> rfl

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)

set_option maxHeartbeats 1200000 in

 
theorem coherentTernaryPrefixWeak
    (U : Ultrafilter ℕ) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
    (hW : ∀ (s : Finset ℕ) (γ : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t ((∑ r ∈ s, γ r • prefixCoherencePhysical N hN c d r i) x)
          ∂std (FullAtomSpace N i)) (U : Filter ℕ)
          (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, γ r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))))
    (m : ℕ) (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ) :
    let e : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
    let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    let role (j : s) := j.val.2
    Tendsto (fun i => ∫ x, smoothPhase t (∑ j : s, β j * jointHybridPolynomial
      (physicalPrefixMask N m) (role j) (c j.val.1 i) x) ∂jointHybridLaw (physicalPrefixMask N m))
      (U : Filter ℕ) (𝓝 (∫ a, ∫ x, physicalPrefixWeakTest role β t a
        (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (globalComplementOnlyCode (e j))) x)
          ∂(ν : Measure (ℕ → ℝ)) ∂μ)) := by
  classical
  let b (r : ℕ) := (Nat.unpair r).1
  let X := physicalComplementSliceL2 N (c ∘ b) physicalPrefixCoeffHead (d ∘ b)
  let p := physicalPrefixPhaseIndex
  let a := globalComplementOnlyCode
  let Z' (n : ℕ) := Z (a n)
  let e : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
  have hf (r i : ℕ) : prefixCoherencePhysical N hN c d (a r) i =
      complementPhysicalRole N X (p r).1 (p r).2.1 (p r).2.2 i := by
    unfold prefixCoherencePhysical
    rw [globalJointTestDecode_complementOnly]
    rfl
  have hC (S : Finset ℕ) (γ : ℕ → ℝ) :=
    hW (S.map a) (Function.extend a γ 0) 1
  have he (γ : ℕ → ℝ) (r : ℕ) : Function.extend a γ 0 (a r) = γ r :=
    a.injective.extend_apply _ _ _
  have hT (S : Finset ℕ) (γ : ℕ → ℝ) :
      Tendsto (fun i => ∫ x, smoothPhase 1 ((∑ r ∈ S, γ r •
        complementPhysicalRole N X (p r).1 (p r).2.1 (p r).2.2 i) x) ∂std (FullAtomSpace N i)) (U : Filter ℕ)
        (𝓝 (∫ x, smoothPhase 1 ((∑ r ∈ S, γ r • Z' r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
    simpa only [Finset.sum_map,he,hf,Z'] using hC S γ
  have h := physicalPrefix_integral_tendsto N (c ∘ b) physicalPrefixCoeffHead (d ∘ b) U
    ((tendsto_atTop.1 hGrow) m) (fun r i w => hd (b r) i w) (R ∘ b) (fun r => hR0 (b r))
    (fun r i => hR (b r) i) p ν Z' hT
    e (fun j h => physicalPrefixCoeffIndex j.val.1 h)
    (fun j : s => physicalPrefixCoeffIndex j.val.1 (fun _ : Fin m => 0)) (fun j => j.val.2) β t
    (fun j h => physicalPrefixSelect_decode (Function.Embedding.subtype (· ∈ s)) j h)
    (fun _ _ _ => by simp only [Function.comp_apply,b,physicalPrefixCoeffIndex_base])
    (fun j h => physicalPrefixCoeffIndex_head j.val.1 h)
  apply h.congr'
  filter_upwards [(tendsto_atTop.1 hGrow) m] with i hi
  simpa only [Function.comp_apply,b,physicalPrefixCoeffIndex_base] using
    (physicalPrefixExpectation_eq N hi (fun j : s => c j.val.1 i) (fun j : s => j.val.2) β t).symm

end Green17.PhaseHaar
end

-- Green17/JointHybridCombineTests.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar

variable {n : ℕ} {J : Type*} [Fintype J]

def hybridTestRoleCoefficients (c : J → (Fin n → Fin 3) → ℝ)
    (role : J → Fin 3) (β : J → ℝ) (t : ℝ) (r : Fin 3) (w : Fin n → Fin 3) : ℝ :=
  ∑ j, if role j = r then (t * β j) * c j w else 0

theorem jointHybridPolynomial_combine (b : Fin n → Bool)
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ)
    (x : ∀ a, JointHybridBlock (b a)) :
    (∑ r, jointHybridPolynomial b r (hybridTestRoleCoefficients c role β t r) x) =
      t * ∑ j, β j * jointHybridPolynomial b (role j) (c j) x := by
  classical
  have he (r : Fin 3) :
      jointHybridPolynomial b r (hybridTestRoleCoefficients c role β t r) x =
        ∑ j, if role j = r then (t * β j) * jointHybridPolynomial b r (c j) x else 0 := by
    unfold jointHybridPolynomial hybridRowPolynomial hybridTestRoleCoefficients
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : role j = r
    · simp only [h, if_true, Finset.mul_sum, mul_assoc]
    · simp [h]
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (role j)]
  · simp [mul_assoc]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

theorem hybridTestRoleCoefficients_degree
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3)
    (β : J → ℝ) (t : ℝ) (D : ℕ) (hD : ∀ j w, D < varyingDegree w → c j w = 0)
    (r : Fin 3) (w : Fin n → Fin 3) (hw : D < varyingDegree w) :
    hybridTestRoleCoefficients c role β t r w = 0 := by
  unfold hybridTestRoleCoefficients
  apply Finset.sum_eq_zero
  intro j _
  simp [hD j w hw]

theorem hybridTestRoleCoefficients_influence
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3)
    (β : J → ℝ) (t : ℝ) (r : Fin 3) (i : Fin n) :
    modeInfluence (hybridTestRoleCoefficients c role β t r) i ≤
      (∑ j, (t * β j)^2) * ∑ j, modeInfluence (c j) i := by
  classical
  unfold modeInfluence
  rw [Finset.sum_comm (s := (Finset.univ : Finset J)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : w i = 0
  · simp [hw]
  · simp only [hw,ite_false,hybridTestRoleCoefficients]
    let b (j : J) := if role j = r then t * β j else 0
    have he (j : J) : (if role j = r then t * β j * c j w else 0) = b j * c j w := by
      by_cases hj : role j = r <;> simp [hj,b]
    simp_rw [he]
    apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => c j w)).trans
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : role j = r
    · simp [b,hj]
    · simpa [b,hj] using (sq_nonneg (t * β j))

theorem hybridTestRoleCoefficients_energy
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3)
    (β : J → ℝ) (t : ℝ) (r : Fin 3) :
    (∑ w, (hybridTestRoleCoefficients c role β t r w)^2) ≤
      (∑ j, (t * β j)^2) * ∑ j, ∑ w, (c j w)^2 := by
  classical
  rw [Finset.sum_comm (s := (Finset.univ : Finset J)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  unfold hybridTestRoleCoefficients
  let b (j : J) := if role j = r then t * β j else 0
  have he (j : J) : (if role j = r then t * β j * c j w else 0) = b j * c j w := by
    by_cases hj : role j = r <;> simp [hj,b]
  simp_rw [he]
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => c j w)).trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : role j = r
  · simp [b,hj]
  · simpa [b,hj] using (sq_nonneg (t * β j))

end Green17.PhaseHaar
end

-- Green17/OrderedFeatureArrays.lean
section
open scoped BigOperators
namespace Green17.PhaseHaar

theorem siteModeDegree_eq_varyingDegree {n : ℕ} (w : Fin n → Fin 3) :
    siteModeDegree w = varyingDegree w := by
  classical
  simp [siteModeDegree,varyingDegree,Fintype.card_subtype]

theorem reindexPhaseCoefficients_energy {n : ℕ} (e : Equiv.Perm (Fin n))
    (c : (Fin n → Fin 3) → ℝ) :
    (∑ w, (reindexPhaseCoefficients e c w)^2) = ∑ w, (c w)^2 :=
  Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ (fun _ => rfl)

theorem smoothPhase_scale (t θ : ℝ) : smoothPhase 1 (t * θ) = smoothPhase t θ := by
  simp [smoothPhase]

end Green17.PhaseHaar
end

-- Green17/SortedPhysicalFeatures.lean
section
open scoped BigOperators
namespace Green17.PhaseHaar

variable (N : ℕ → ℕ)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ) (R : ℕ → ℝ)

def orderedFeature (e : ∀ i, Equiv.Perm (Fin (N i))) (r i : ℕ) :
    (Fin (N i) → Fin 3) → ℝ := reindexPhaseCoefficients (e i) (c r i)

def featureInfluenceBudget (r : ℕ) : ℝ := (d r : ℝ) * (R r)^2

theorem exists_orderedFeatures
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ e : ∀ i, Equiv.Perm (Fin (N i)),
      (∀ r i w, d r < siteModeDegree w → orderedFeature N c e r i w = 0) ∧
      (∀ r i, (∑ w, (orderedFeature N c e r i w)^2) ≤ (R r)^2) ∧
      (∀ r i m (s : Fin (N i)), r < i → m ≤ s.val →
        modeInfluence (orderedFeature N c e r i) s ≤
          (influenceWeight (featureInfluenceBudget d R) r)⁻¹/(m+1 : ℝ)) := by
  have hB : ∀ r, 0 ≤ featureInfluenceBudget d R r := by
    intro r; unfold featureInfluenceBudget; positivity
  have hBudget (i r : ℕ) :
      (∑ s, modeInfluence (c r i) s) ≤ featureInfluenceBudget d R r := by
    apply (sum_modeInfluence_le (c r i) (d r) (fun w h => hd r i w (by
      simpa only [siteModeDegree_eq_varyingDegree] using h))).trans
    exact mul_le_mul_of_nonneg_left (hR r i) (by positivity)
  obtain ⟨e,he⟩ := exists_countableInfluenceOrder N (fun i r => modeInfluence (c r i))
    (featureInfluenceBudget d R) hB (fun i r s => modeInfluence_nonneg _ _) hBudget
  refine ⟨e,?_,?_,?_⟩
  · intro r i w hw
    unfold orderedFeature reindexPhaseCoefficients
    apply hd
    simpa only [siteModeDegree_eq_varyingDegree,varyingDegree_phasePerm] using hw
  · intro r i
    unfold orderedFeature
    rw [reindexPhaseCoefficients_energy]
    exact hR r i
  · intro r i m s hr hs
    unfold orderedFeature
    rw [modeInfluence_phasePerm]
    let a := influenceWeight (featureInfluenceBudget d R) r
    have ha : 0 < a := influenceWeight_pos _ hB r
    have H := he i r m s hr hs
    calc
      _ ≤ (1/(m+1:ℝ))/a := (le_div_iff₀ ha).2 (by simpa only [a,mul_comm] using H)
      _ = _ := by simp only [a,div_eq_mul_inv,one_mul]; ring

end Green17.PhaseHaar
end

-- Green17/PhysicalSelectiveTests.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar

variable {n : ℕ} {J : Type*} [Fintype J]

noncomputable def hybridCharacteristic (b : Fin n → Bool)
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ) : ℂ :=
  ∫ x, smoothPhase t (∑ j, β j * jointHybridPolynomial b (role j) (c j) x) ∂jointHybridLaw b

theorem hybridCharacteristic_roleCoeffs (b : Fin (n+1) → Bool)
    (c : J → (Fin (n+1) → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ) :
    hybridCharacteristic b c role β t = jointHybridPhaseValue b (hybridTestRoleCoefficients c role β t) := by
  unfold hybridCharacteristic jointHybridPhaseValue jointHybridTestPhase
  simp only [jointHybridPolynomial_combine, smoothPhase_scale]

theorem hybridCharacteristic_selective (L R : Fin n → Bool)
    (hmono : ∀ i, L i = true → R i = true) (c : J → (Fin n → Fin 3) → ℝ)
    (role : J → Fin 3) (β : J → ℝ) (t : ℝ) (d : ℕ)
    (hd : ∀ j w, d < siteModeDegree w → c j w = 0)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hmax : ∀ i, L i ≠ R i → ∀ r,
      modeInfluence (hybridTestRoleCoefficients c role β t r) i ≤ δ) :
    dist (hybridCharacteristic L c role β t) (hybridCharacteristic R c role β t) ≤
      (216*36^(2*d):ℝ) * Real.sqrt δ * (d : ℝ) *
        ∑ r, ∑ w, (hybridTestRoleCoefficients c role β t r w)^2 := by
  cases n with
  | zero =>
    have h : L = R := funext fun i => i.elim0
    rw [h,dist_self]
    positivity
  | succ n =>
    rw [dist_comm,dist_eq_norm,hybridCharacteristic_roleCoeffs,hybridCharacteristic_roleCoeffs]
    exact jointHybrid_replace_selective_maxInfluence L R hmono _
      d (hybridTestRoleCoefficients_degree c role β t d
        (fun j w h => hd j w (by rwa [siteModeDegree_eq_varyingDegree]))) δ hδ hmax

end Green17.PhaseHaar
end

-- Green17/HybridCharacteristicReindex.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar

theorem hybridCharacteristic_reindex {n : ℕ} {J : Type*} [Fintype J]
    (b : Fin n → Bool) (e : Equiv.Perm (Fin n))
    (c : J → (Fin n → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ) :
    hybridCharacteristic (b ∘ e) (fun j => reindexPhaseCoefficients e (c j)) role β t =
      hybridCharacteristic b c role β t := by
  let p := MeasurableEquiv.piCongrLeft (fun i => JointHybridBlock (b i)) e
  have hp : MeasurePreserving p (jointHybridLaw (b ∘ e)) (jointHybridLaw b) :=
    measurePreserving_piCongrLeft (fun i => jointHybridBlockMeasure (b i)) e
  unfold hybridCharacteristic
  calc
    _ = ∫ x, smoothPhase t (∑ j, β j * jointHybridPolynomial b (role j) (c j) (p x))
        ∂jointHybridLaw (b ∘ e) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [jointHybridPolynomial_phasePerm b e]
      rfl
    _ = _ := hp.integral_comp' (fun y => smoothPhase t (∑ j, β j * jointHybridPolynomial b (role j) (c j) y))

end Green17.PhaseHaar
end

-- Green17/PhysicalPrefixError.lean
section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace Green17.PhaseHaar

variable (N : ℕ → ℕ) (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ)
variable (d : ℕ → ℕ) (R W : ℕ → ℝ)

noncomputable def prefixTestTailDelta
    (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ) (m : ℕ) : ℝ :=
  ((∑ j : s, (t * β j)^2) * ∑ j : s, W j.val.1)/(m+1 : ℝ)

 
theorem physicalPrefix_error
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2)
    (hW : ∀ r, 0 ≤ W r)
    (hTail : ∀ r i m (a : Fin (N i)), r < i → m ≤ a.val →
      modeInfluence (c r i) a ≤ W r/(m+1 : ℝ))
    (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ) :
    ∃ (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧ ∀ m, ∀ᶠ i in (U : Filter ℕ),
       dist (hybridCharacteristic (fun _ : Fin (N i) => false)
              (fun j : s => c j.val.1 i) (fun j => j.val.2) β t)
            (hybridCharacteristic (physicalPrefixMask N m)
              (fun j : s => c j.val.1 i) (fun j => j.val.2) β t) ≤ ε m := by
  let D := s.sup Prod.fst
  let D' := s.sup (fun j => d j.1)
  let A : ℝ := ∑ j : s, (t * β j)^2
  let B : ℝ := ∑ j : s, W j.val.1
  let E : ℝ := ∑ j : s, (R j.val.1)^2
  let C : ℝ := 216*36^(2*D')
  let δ (m : ℕ) := prefixTestTailDelta W s β t m
  let ε (m : ℕ) := C * Real.sqrt (δ m) * (D' : ℝ) * (3*A*E)
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hW j.val.1
  have hDzero : Tendsto δ atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (A*B)
    simpa only [δ,prefixTestTailDelta,A,B,mul_zero,mul_one_div] using h
  have hz : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => Real.sqrt (δ m)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hDzero
    have h2 := Tendsto.const_mul C h1
    have h3 := Tendsto.mul_const (D' : ℝ) h2
    have h4 := Tendsto.mul_const (3*A*E) h3
    simpa only [Real.sqrt_zero,mul_zero,zero_mul] using h4
  refine ⟨ε,hz,fun m => ?_⟩
  have hi : ∀ᶠ i in (U : Filter ℕ), D+1 ≤ i :=
    hU (eventually_ge_atTop (D+1))
  filter_upwards [hi] with i hi
  let f (j : s) := c j.val.1 i
  let role (j : s) := j.val.2
  let k := hybridTestRoleCoefficients f role β t
  have hk (j : s) : j.val.1 < i :=
    (Finset.le_sup (f := Prod.fst) j.property).trans_lt (Nat.lt_of_succ_le hi)
  have hd' (j : s) w (hw : D' < siteModeDegree w) : f j w = 0 :=
    hd _ _ _ ((Finset.le_sup (f := fun z => d z.1) j.property).trans_lt hw)
  have hInf (a : Fin (N i)) (ha : (fun _ : Fin (N i) => false) a ≠ physicalPrefixMask N m a)
      (r : Fin 3) : modeInfluence (k r) a ≤ δ m := by
    have hm : m ≤ a.val := by
      by_contra h
      exact ha (by simp [physicalPrefixMask,Nat.lt_of_not_ge h])
    refine (hybridTestRoleCoefficients_influence f role β t r a).trans ?_
    change A * (∑ j : s, modeInfluence (f j) a) ≤ _
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset s)) (fun j _ => hTail j.val.1 i m a (hk j) hm)
    apply (mul_le_mul_of_nonneg_left h hA).trans
    have hS : (∑ j : s, W j.val.1/(m+1 : ℝ)) = B/(m+1 : ℝ) := (Finset.sum_div _ _ _).symm
    rw [hS,← mul_div_assoc]
    rfl
  have hE : (∑ r, ∑ w, (k r w)^2) ≤ 3*A*E := by
    have he (r : Fin 3) : (∑ w, (k r w)^2) ≤ A*E := by
      apply (hybridTestRoleCoefficients_energy f role β t r).trans
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hR j.val.1 i)) hA
    calc
      _ ≤ ∑ _r : Fin 3, A*E := Finset.sum_le_sum (fun r _ => he r)
      _ = _ := by simp [nsmul_eq_mul]; ring
  refine (hybridCharacteristic_selective (fun _ => false) (physicalPrefixMask N m)
    (fun _ h => by cases h) f role β t D' hd' (δ m) ?_ hInf).trans ?_
  · exact div_nonneg (mul_nonneg hA hB) (by positivity)
  · exact mul_le_mul_of_nonneg_left hE (by positivity)

end Green17.PhaseHaar
end

-- Green17/TernaryReplacementError.lean
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable (γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure γ]

noncomputable def tailCentered {m : ℕ} (c : RawCoefficientFamily m (ℕ → ℝ)) :
    RawCoefficientFamily m (ℕ → ℝ) :=
  fun k z => c k z - averagedTailCoefficient c k z.1

theorem tailCentered_memLp {m : ℕ} (c : RawCoefficientFamily m (ℕ → ℝ))
    (hm : ∀ h, Measurable (c h))
    (hc : ∀ h, MemLp (c h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) (h : Fin m → Fin 3) :
    MemLp (tailCentered c h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)) :=
  (hc h).sub ((averagedTailCoefficient_memLp γ c hm hc h).comp_measurePreserving
    (measurePreserving_fst (μ := γ) (ν := rawLaterLaw gaussianPairMeasure m)))

theorem hybridRawPolynomial_center_value (b : Bool) (m : ℕ)
    (c : RawCoefficientFamily m (ℕ → ℝ))
    (q : (Fin m → RoleHybridSite b) × ((ℕ → ℝ) × GaussianRawTail m)) :
    hybridRawPolynomial b m (tailCentered c) q = hybridRawPolynomial b m c q -
      ∑ k, physicalHeadScore (fun _ : Fin m => b) k q.1 * averagedTailCoefficient c k q.2.1 := by
  unfold hybridRawPolynomial tailCentered
  simp_rw [mul_sub,Finset.sum_sub_distrib]

theorem norm_hybridCentered_eq_gaussian_projection (m : ℕ)
    (c : RawCoefficientFamily m (ℕ → ℝ))
    (hm : ∀ h, Measurable (c h))
    (hc : ∀ h, MemLp (c h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)))
    (f : ResidualWord true → ℝ) (hf : MemLp f 2 (roleRawProd γ true))
    (he : f =ᵐ[roleRawProd γ true] hybridRawPolynomial true m c ∘ hybridRawRead m) :
    ‖hybridRawLp γ false m (tailCentered c) (tailCentered_memLp γ c hm hc)‖ =
      ‖hf.toLp f - infinitePrefixLp γ true m (averagedTailCoefficient c)
        (averagedTailCoefficient_memLp γ c hm hc)‖ := by
  rw [hybridRawLp_norm_eq γ false true]
  let g := hybridRawLp γ true m (tailCentered c) (tailCentered_memLp γ c hm hc)
  let h := infinitePrefixLp γ true m (averagedTailCoefficient c) (averagedTailCoefficient_memLp γ c hm hc)
  let r := hybridRawRead (R := ℕ → ℝ) m
  let p := hybridRawRead_preserving γ m
  let T :
      (((Fin m → RoleHybridSite true) × ((ℕ → ℝ) × GaussianRawTail m)) →₂[hybridRawMeasure γ true m] ℝ) →ₗᵢ[ℝ]
        (ResidualWord true →₂[roleRawProd γ true] ℝ) := Lp.compMeasurePreservingₗᵢ ℝ r p
  have hg : T g = hf.toLp f - h := by
    apply Lp.ext
    have h1 := Lp.coeFn_compMeasurePreserving g p
    have h2 := p.quasiMeasurePreserving.ae_eq_comp
      (hybridRawPolynomial_memLp γ true m (tailCentered c) (tailCentered_memLp γ c hm hc)).coeFn_toLp
    filter_upwards [h1.trans h2, Lp.coeFn_sub (hf.toLp f) h, hf.coeFn_toLp,
      infinitePrefixLp_ae γ true m _ _,he] with x hx hs hxf hh hfe
    change Lp.compMeasurePreserving (hybridRawRead m) p g x = _
    rw [hx,hs]
    change hybridRawPolynomial true m (tailCentered c) (r x) = (hf.toLp f) x - h x
    rw [hxf,hh,hfe,hybridRawPolynomial_center_value]
    rfl
  change ‖g‖ = ‖hf.toLp f - h‖
  rw [← hg]
  exact (T.norm_map g).symm

end Green17.PhaseHaar
end

-- Green17/OriginalTernaryCharacteristic.lean
section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

set_option maxHeartbeats 1000000 in

 
theorem exists_originalTernary_characteristic
    (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (e : ∀ i, Equiv.Perm (Fin (N i)))
      (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let p (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (p m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (p m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (complementRoleCoordinates (physicalPrefixPhaseIndex r).1
        (physicalPrefixPhaseIndex r).2.2) (ν : Measure (ℕ → ℝ)))) ∧
      ∀ (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ),
        let role (j : s) := j.val.2
        let lim (m : ℕ) :=
          let idx : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
          let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
          ∫ a, ∫ x, physicalPrefixWeakTest role β t a
            (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (idx j)) x)
            ∂(ν : Measure (ℕ → ℝ)) ∂μ
        ∃ L, Tendsto lim atTop (𝓝 L) ∧
          Tendsto (fun i => hybridCharacteristic (fun _ : Fin (N i) => false)
            (fun j : s => c j.val.1 i) role β t) (U : Filter ℕ) (𝓝 L) := by
  classical
  obtain ⟨e,hed,heR,heTail⟩ := exists_orderedFeatures N c d R hd hR
  let f := orderedFeature N c e
  obtain ⟨F,ν,Z,hν,hSupp,hW⟩ := exists_jointHybridPrefix_globalWeak N hN U hU hGrow f d hed R hR0 heR
  refine ⟨e,F,ν,Z,hν,hSupp,?_⟩
  intro s β t
  let W r := (influenceWeight (featureInfluenceBudget d R) r)⁻¹
  have h0 (r : ℕ) : 0 ≤ featureInfluenceBudget d R r := by unfold featureInfluenceBudget; positivity
  have hw (r : ℕ) : 0 ≤ W r := (inv_pos.mpr (influenceWeight_pos _ h0 r)).le
  obtain ⟨ε,hε,hErr⟩ := physicalPrefix_error N f d R W U hU hed heR hw heTail s β t
  obtain ⟨L,hLm,hLo⟩ := exists_tendsto_of_approx_cutoffs (U : Filter ℕ)
    (fun i => hybridCharacteristic (fun _ : Fin (N i) => false) (fun j : s => f j.val.1 i)
      (fun j => j.val.2) β t)
    (fun m i => hybridCharacteristic (physicalPrefixMask N m) (fun j : s => f j.val.1 i)
      (fun j => j.val.2) β t) _ ε hε (fun m => hW m s β t) hErr
  refine ⟨L,hLm,hLo.congr' (Eventually.of_forall fun i => ?_)⟩
  exact hybridCharacteristic_reindex (fun _ : Fin (N i) => false) (e i)
    (fun j : s => c j.val.1 i) (fun j => j.val.2) β t

end Green17.PhaseHaar
end

-- Green17/HybridTerminalL2Compare.lean
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.PrefixHitting Green17.SymmetricChaos

variable (ξ γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure γ]
variable (j : Fin 3) (hj : MeasurePreserving (residualRoleProductRead j) ξ (roleRawProd γ true))

noncomputable def jointHybridRealization (m : ℕ) (c : RawCoefficientFamily m (ℕ → ℝ))
    (hc : ∀ k, MemLp (c k) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) :
    JointRawResidualSpace →₂[ξ.prod rawJointWordLaw] ℝ :=
  Lp.compMeasurePreserving (mixedTernaryTerminalRead m j)
    (mixedTernaryTerminalRead_preserving ξ γ m j hj) (hybridRawLp γ false m c hc)

noncomputable def jointTerminalPull :
    (ResidualWord false →₂[roleRawProd γ false] ℝ) →ₗᵢ[ℝ]
      (JointRawResidualSpace →₂[ξ.prod rawJointWordLaw] ℝ) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fullTernaryTerminalRead j)
    (fullTernaryTerminalRead_preserving ξ γ j hj)

theorem jointHybridRealization_ae (m : ℕ)
    (c : RawCoefficientFamily m (ℕ → ℝ))
    (hc : ∀ k, MemLp (c k) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m))) :
    (jointHybridRealization ξ γ j hj m c hc : JointRawResidualSpace → ℝ) =ᵐ[ξ.prod rawJointWordLaw]
      hybridRawPolynomial false m c ∘ mixedTernaryTerminalRead m j := by
  let mp := mixedTernaryTerminalRead_preserving ξ γ m j hj
  exact (Lp.coeFn_compMeasurePreserving (hybridRawLp γ false m c hc) mp).trans
    (mp.quasiMeasurePreserving.ae_eq_comp (hybridRawPolynomial_memLp γ false m c hc).coeFn_toLp)

theorem jointHybridRealization_error (m : ℕ) (c : RawCoefficientFamily m (ℕ → ℝ))
    (hm : ∀ h, Measurable (c h))
    (hc : ∀ h, MemLp (c h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)))
    (f : ResidualWord true → ℝ) (hf : MemLp f 2 (roleRawProd γ true))
    (he : f =ᵐ[roleRawProd γ true] hybridRawPolynomial true m c ∘ hybridRawRead m) :
    ‖jointHybridRealization ξ γ j hj m c hc -
      jointTerminalPull ξ γ j hj (infinitePrefixLp γ false m (averagedTailCoefficient c)
        (averagedTailCoefficient_memLp γ c hm hc))‖ =
      ‖hf.toLp f - infinitePrefixLp γ true m (averagedTailCoefficient c)
        (averagedTailCoefficient_memLp γ c hm hc)‖ := by
  let p := jointHybridRealization ξ γ j hj m c hc
  let q := jointTerminalPull ξ γ j hj (infinitePrefixLp γ false m (averagedTailCoefficient c)
      (averagedTailCoefficient_memLp γ c hm hc))
  let k := jointHybridRealization ξ γ j hj m (tailCentered c) (tailCentered_memLp γ c hm hc)
  have hk : p - q = k := by
    apply Lp.ext
    have hp := jointHybridRealization_ae ξ γ j hj m c hc
    have hk := jointHybridRealization_ae ξ γ j hj m (tailCentered c) (tailCentered_memLp γ c hm hc)
    let Q := infinitePrefixLp γ false m (averagedTailCoefficient c)
      (averagedTailCoefficient_memLp γ c hm hc)
    let mp := fullTernaryTerminalRead_preserving ξ γ j hj
    have hq := (Lp.coeFn_compMeasurePreserving Q mp).trans
      (mp.quasiMeasurePreserving.ae_eq_comp (infinitePrefixLp_ae γ false m _ _))
    filter_upwards [Lp.coeFn_sub p q,hp,hk,hq] with x hx hpx hkx hqx
    rw [hx]
    change jointHybridRealization ξ γ j hj m c hc x - q x =
      jointHybridRealization ξ γ j hj m (tailCentered c) (tailCentered_memLp γ c hm hc) x
    rw [hpx,hkx]
    change q x = _ at hqx
    rw [hqx]
    simp only [Function.comp_apply,hybridRawPolynomial_center_value]
    rfl
  change ‖p-q‖ = _
  rw [hk]
  unfold k jointHybridRealization
  rw [Lp.norm_compMeasurePreserving]
  exact norm_hybridCentered_eq_gaussian_projection γ m c hm hc f hf he

end Green17.PhaseHaar
end

-- Green17/JointTernaryTerminalConvergence.lean
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.PrefixHitting

variable (ξ γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure ξ] [IsProbabilityMeasure γ]
variable (H : ∀ j, MeasurePreserving (residualRoleProductRead j) ξ (roleRawProd γ true))

include H in

 
theorem exists_jointTernaryTerminal_L2
    (c : ∀ m, RawCoefficientFamily m (ℕ → ℝ)) (hm : ∀ m h, Measurable (c m h))
    (hc : ∀ m h, MemLp (c m h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)))
    (f : ResidualWord true → ℝ) (hf : Measurable f) (hL : MemLp f 2 (roleRawProd γ true))
    (he : ∀ m, f =ᵐ[roleRawProd γ true] hybridRawPolynomial true m (c m) ∘ hybridRawRead m) :
    ∃ z : ResidualWord false →₂[roleRawProd γ false] ℝ, ∀ j,
      Tendsto (fun m => jointHybridRealization ξ γ j (H j) m (c m) (hc m))
        atTop (𝓝 (jointTerminalPull ξ γ j (H j) z)) := by
  obtain ⟨z,hF,hG⟩ := exists_infiniteTernaryPrefix_completion γ c hm hc f hf hL he
  refine ⟨z,fun j => ?_⟩
  let T := jointTerminalPull ξ γ j (H j)
  let G m := infinitePrefixLp γ true m (averagedTailCoefficient (c m))
    (averagedTailCoefficient_memLp γ (c m) (hm m) (hc m))
  let A m := T (infinitePrefixLp γ false m (averagedTailCoefficient (c m))
    (averagedTailCoefficient_memLp γ (c m) (hm m) (hc m)))
  let V m := jointHybridRealization ξ γ j (H j) m (c m) (hc m)
  have hA : Tendsto A atTop (𝓝 (T z)) := T.continuous.continuousAt.tendsto.comp hF
  have hD (m : ℕ) : dist (V m) (A m) = dist (G m) (hL.toLp f) := by
    rw [dist_comm (G m),dist_eq_norm,dist_eq_norm]
    exact jointHybridRealization_error ξ γ j (H j) m (c m) (hm m) (hc m) f hL (he m)
  have h0 : Tendsto (fun m => dist (V m) (A m)) atTop (𝓝 0) := by
    simp_rw [hD]
    exact tendsto_iff_dist_tendsto_zero.mp hG
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => 0)
    (h := fun m => dist (V m) (A m) + dist (A m) (T z))
  · exact tendsto_const_nhds
  · simpa only [add_zero] using h0.add (tendsto_iff_dist_tendsto_zero.mp hA)
  · exact fun _ => dist_nonneg
  · exact fun m => dist_triangle (V m) (A m) (T z)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem continuous_lpSmoothPhaseIntegral (t : ℝ) :
    Continuous (fun f : Ω →₂[μ] ℝ => ∫ x, smoothPhase t (f x) ∂μ) := by
  apply (LipschitzWith.continuous
    (K := ‖t‖₊) (f := fun f : Ω →₂[μ] ℝ => ∫ x, smoothPhase t (f x) ∂μ))
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [dist_eq_norm]
  exact norm_integral_smoothPhase_sub_le t f g

theorem lp_finite_smoothPhase_tendsto {I J : Type*} (u : Filter I) (s : Finset J)
    (f : J → I → Ω →₂[μ] ℝ) (z : J → Ω →₂[μ] ℝ) (h : ∀ j ∈ s, Tendsto (f j) u (𝓝 (z j)))
    (β : J → ℝ) (t : ℝ) :
    Tendsto (fun i => ∫ x, smoothPhase t ((∑ j ∈ s, β j • f j i) x) ∂μ) u
      (𝓝 (∫ x, smoothPhase t ((∑ j ∈ s, β j • z j) x) ∂μ)) :=
  (continuous_lpSmoothPhaseIntegral μ t).continuousAt.tendsto.comp
    (tendsto_finsetSum _ fun j hj => (h j hj).const_smul (β j))

end Green17.PhaseHaar
end

-- Green17/ActualHybridCharacteristicBridge.lean
section
open Filter MeasureTheory
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.PrefixHitting Green17.SymmetricChaos HermiteProduct

variable (ξ ν : ProbabilityMeasure (ℕ → ℝ)) (γ : Measure (ℕ → ℝ)) [IsProbabilityMeasure γ]
variable (mp : MeasurePreserving (coordinateRelabel complementResidualRename)
  (ξ : Measure (ℕ → ℝ)) (ν : Measure (ℕ → ℝ)))
variable (H : ∀ j, MeasurePreserving (residualRoleProductRead j) (ξ : Measure (ℕ → ℝ)) (roleRawProd γ true))
variable (Z : ℕ → (ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)

theorem globalComplementPrefixSelect_coherent {m : ℕ} (s : Finset (ℕ × Fin 3))
    (j : s) (h : Fin m → Fin 3) :
    globalComplementOnlyCode (physicalPrefixSelect (Function.Embedding.subtype (· ∈ s)) (j,h)) =
      coherentCoeffCode j.val.1 h j.val.2 := rfl

include mp in
set_option maxHeartbeats 1500000 in

 
theorem actualHybridCharacteristic_eq (m : ℕ) (s : Finset (ℕ × Fin 3))
    (β : s → ℝ) (t : ℝ) (c : ℕ → RawCoefficientFamily m (ℕ → ℝ))
    (hc : ∀ r h, MemLp (c r h) 2 (γ.prod (rawLaterLaw gaussianPairMeasure m)))
    (hCoeff : ∀ r h j, ((Z (coherentCoeffCode r h j)) : (ℕ → ℝ) → ℝ) ∘
       coordinateRelabel complementResidualRename =ᵐ[(ξ : Measure (ℕ → ℝ))] c r h ∘ residualLaterPairRead m j) :
    let e : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
    let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    (∫ x, smoothPhase t ((∑ j : s, β j • jointHybridRealization
      (ξ : Measure (ℕ → ℝ)) γ j.val.2 (H j.val.2) m (c j.val.1) (hc j.val.1)) x)
      ∂((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw)) =
    (∫ a, ∫ x, physicalPrefixWeakTest (fun j : s => j.val.2) β t a
      (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (globalComplementOnlyCode (e j))) x)
        ∂(ν : Measure (ℕ → ℝ)) ∂μ) := by
  classical
  let ζ := (ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw
  let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
  let e : (s × (Fin m → Fin 3)) ↪ ℕ := physicalPrefixSelect (Function.Embedding.subtype (· ∈ s))
  let V (j : s) := jointHybridRealization (ξ : Measure (ℕ → ℝ)) γ j.val.2 (H j.val.2) m
    (c j.val.1) (hc j.val.1)
  let φ (a : Fin m → ternaryPhaseSupport) (x : ℕ → ℝ) :=
    physicalPrefixWeakTest (fun j : s => j.val.2) β t a
      (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (globalComplementOnlyCode (e j))) x)
  let G (x : JointRawResidualSpace) : ℂ := φ (rawPrefix m x.2)
    (coordinateRelabel complementResidualRename x.1)
  have hV : ∀ᵐ x ∂ζ, ∀ j : s, V j x =
      hybridRawPolynomial false m (c j.val.1) (mixedTernaryTerminalRead m j.val.2 x) := by
    exact ae_all_iff.2 (fun j => jointHybridRealization_ae (ξ : Measure (ℕ → ℝ))
      γ j.val.2 (H j.val.2) m _ _)
  have hZ : ∀ᵐ x ∂(ξ : Measure (ℕ → ℝ)), ∀ (j : s) (h : Fin m → Fin 3),
      Z (globalComplementOnlyCode (e (j,h))) (coordinateRelabel complementResidualRename x) =
      c j.val.1 h (residualLaterPairRead m j.val.2 x) := by
    apply ae_all_iff.2
    intro j
    apply ae_all_iff.2
    intro h
    rw [show globalComplementOnlyCode (e (j,h)) = coherentCoeffCode j.val.1 h j.val.2 from
      globalComplementPrefixSelect_coherent s j h]
    exact hCoeff _ _ _
  let hfst := measurePreserving_fst (μ := (ξ : Measure (ℕ → ℝ))) (ν := rawJointWordLaw)
  have hZ' := hfst.quasiMeasurePreserving.ae hZ
  have his : (fun x => smoothPhase t ((∑ j : s, β j • V j) x)) =ᵐ[ζ] G := by
    have he := (Lp.coeFn_finsetSum Finset.univ (fun j : s => β j • V j)).trans
      (eventuallyEq_sum (fun j _ => Lp.coeFn_smul (β j) (V j)))
    filter_upwards [hV,hZ',he] with x hv hz hx
    rw [hx]
    unfold G φ physicalPrefixWeakTest lpVectorRead
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,BoundedContinuousFunction.mkOfBound_coe,
      ContinuousMap.coe_mk,WithLp.ofLp_toLp]
    change smoothPhase t (∑ j : s, β j * V j x) =
      smoothPhase t (∑ j : s, β j * ∑ h, physicalRawHeadMode (rawPrefix m x.2) j.val.2 h *
        Z (globalComplementOnlyCode (e (j,h))) (coordinateRelabel complementResidualRename x.1))
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hv j]
    congr 1
    unfold hybridRawPolynomial
    apply Finset.sum_congr rfl
    intro h _
    rw [hz j h]
    rfl
  have hOrig : Integrable (fun x => smoothPhase t ((∑ j : s, β j • V j) x)) ζ :=
    integrable_smoothPhase_comp (Lp.aestronglyMeasurable _) t
  have hG : Integrable G ζ := hOrig.congr his
  change (∫ x, smoothPhase t ((∑ j : s, β j • V j) x) ∂ζ) = _
  rw [integral_congr_ae his,integral_prod_symm G hG]
  have hφ (a : Fin m → ternaryPhaseSupport) : AEStronglyMeasurable (φ a) (ν : Measure (ℕ → ℝ)) :=
    (physicalPrefixWeakTest _ _ _ a).continuous.measurable.comp_aemeasurable
      (aemeasurable_lpVectorRead _ _) |>.aestronglyMeasurable
  have hI (a : Fin m → ternaryPhaseSupport) :
      (∫ x, φ a (coordinateRelabel complementResidualRename x) ∂(ξ : Measure (ℕ → ℝ))) =
      ∫ x, φ a x ∂(ν : Measure (ℕ → ℝ)) := by
    rw [← integral_map mp.aemeasurable (mp.map_eq.symm ▸ hφ a),mp.map_eq]
  unfold G
  simp_rw [hI]
  have hP : MeasurePreserving (rawPrefix (B := ternaryPhaseSupport) m) rawJointWordLaw μ :=
    ⟨measurable_rawPrefix m,infiniteRawPrefix_map _ m⟩
  let L (a : Fin m → ternaryPhaseSupport) := ∫ x, φ a x ∂(ν : Measure (ℕ → ℝ))
  have hL : Measurable L := measurable_of_finite _
  change (∫ a, L (rawPrefix m a) ∂rawJointWordLaw) = ∫ a, L a ∂μ
  rw [← integral_map hP.aemeasurable hL.aestronglyMeasurable,hP.map_eq]

end Green17.PhaseHaar
end

-- Green17/OriginalTernaryTerminalLaw.lean
section
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct Green17.PrefixHitting

set_option maxHeartbeats 1800000 in

 
theorem exists_originalTernary_terminalLaw
    (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ξ : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ResidualWord false → ℝ),
      let γ := (ξ : Measure (ℕ → ℝ)).map (residualRoleRead 0)
      let b m := fun a => physicalPadForm N U m (F m a)
      let D m := catalogueDegrees U (FullRoleSpace N) (b m)
      let A m := catalogueFamilies U (FullRoleSpace N) (b m)
      TernaryMixedRoleMarginals (fun i => Fin (N i)) U
        (physicalResidualDegree (J := ℕ) (complementResidualDegree D))
        (physicalResidualCatalogue (fun i => Fin (N i)) U hU (globalPhysicalSite N hN)
          (complementResidualDegree D) (complementResidualFamily N D A)) ξ ∧
      (∀ r, Measurable (Z r)) ∧
      ∀ (s : Finset (ℕ × Fin 3)) (β : s → ℝ) (t : ℝ),
        Tendsto (fun i => hybridCharacteristic (fun _ : Fin (N i) => false)
          (fun j : s => c j.val.1 i) (fun j => j.val.2) β t) (U : Filter ℕ)
        (𝓝 (∫ x : JointRawResidualSpace, smoothPhase t
          (∑ j : s, β j * Z j.val.1 (fullTernaryTerminalRead j.val.2 x))
            ∂((ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw))) := by
  classical
  obtain ⟨e,hed,heR,heT⟩ := exists_orderedFeatures N c d R hd hR
  let g := orderedFeature N c e
  obtain ⟨F,ν,ξ,Q,C,hξ,hmap,hLaw,hC,hCoeff,hCL,hF,hW⟩ :=
    exists_residualTerminalData N hN U hU g d hGrow hed R hR0 heR
  let γ := (ξ : Measure (ℕ → ℝ)).map (residualRoleRead 0)
  letI : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_coordinateRelabel _).aemeasurable).mpr inferInstance
  let ζ := (ξ : Measure (ℕ → ℝ)).prod rawJointWordLaw
  have hg (r : ℕ) := exists_jointTernaryTerminal_L2 (ξ : Measure (ℕ → ℝ)) γ hLaw
    (C r) (hC r) (hCL r) (allGaussianResidualFeature (C r)) (hF r).1 (hF r).2.1 (hF r).2.2
  choose P hP using hg
  let V (r : ℕ) (j : Fin 3) (m : ℕ) :=
    jointHybridRealization (ξ : Measure (ℕ → ℝ)) γ j (hLaw j) m (C r m) (hCL r m)
  let W (r : ℕ) (j : Fin 3) := jointTerminalPull (ξ : Measure (ℕ → ℝ)) γ j (hLaw j) (P r)
  have hPae (r : ℕ) := (Lp.memLp (P r)).aestronglyMeasurable.aemeasurable
  let Z (r : ℕ) := (hPae r).mk (P r)
  refine ⟨F,ξ,Z,hξ,fun r => (hPae r).measurable_mk,?_⟩
  intro s β t
  let εW (r : ℕ) := (influenceWeight (featureInfluenceBudget d R) r)⁻¹
  have hB (r : ℕ) : 0 ≤ featureInfluenceBudget d R r := by unfold featureInfluenceBudget; positivity
  obtain ⟨ε,hε,hERR⟩ := physicalPrefix_error N g d R εW U hU hed heR
    (fun r => (inv_pos.mpr (influenceWeight_pos _ hB r)).le) heT s β t
  let hY := fun m i => hybridCharacteristic (physicalPrefixMask N m)
    (fun j : s => g j.val.1 i) (fun j => j.val.2) β t
  let lim (m : ℕ) := ∫ x, smoothPhase t ((∑ j : s, β j • V j.val.1 j.val.2 m) x) ∂ζ
  let f (m : ℕ) := ∫ x, smoothPhase t ((∑ j : s, β j • W j.val.1 j.val.2) x) ∂ζ
  have hlim : Tendsto lim atTop (𝓝 (f 0)) :=
    lp_finite_smoothPhase_tendsto ζ atTop Finset.univ _ _
      (fun j _ => hP j.val.1 j.val.2) β t
  have hCut (m : ℕ) : Tendsto (hY m) (U : Filter ℕ) (𝓝 (lim m)) := by
    have h := coherentTernaryPrefixWeak N hN g d U hGrow hed R hR0 heR ν Q hW m s β t
    have heq := actualHybridCharacteristic_eq ξ ν γ hmap hLaw Q m s β t (fun r => C r m)
      (fun r => hCL r m) (fun r => hCoeff r m)
    dsimp only at h heq
    rw [← heq] at h
    exact h
  have hMain := tendsto_of_eventually_approx_cutoffs (U : Filter ℕ) _ hY lim (f 0) ε hε hlim hCut hERR
  have hOrig := hMain.congr' (Eventually.of_forall (fun i =>
    hybridCharacteristic_reindex (fun _ : Fin (N i) => false) (e i)
      (fun j : s => c j.val.1 i) (fun j => j.val.2) β t))
  have hFinal : f 0 = (∫ x : JointRawResidualSpace, smoothPhase t
      (∑ j : s, β j * Z j.val.1 (fullTernaryTerminalRead j.val.2 x)) ∂ζ) := by
    apply integral_congr_ae
    have H := (Lp.coeFn_finsetSum Finset.univ (fun j : s => β j • W j.val.1 j.val.2)).trans
      (eventuallyEq_sum (fun j _ => Lp.coeFn_smul (β j) (W j.val.1 j.val.2)))
    have hWae : ∀ᵐ x ∂ζ, ∀ j : s,
        W j.val.1 j.val.2 x = Z j.val.1 (fullTernaryTerminalRead j.val.2 x) := by
      apply ae_all_iff.2
      intro j
      let p := fullTernaryTerminalRead_preserving (ξ : Measure (ℕ → ℝ)) γ j.val.2 (hLaw j.val.2)
      exact (Lp.coeFn_compMeasurePreserving (P j.val.1) p).trans
        (p.quasiMeasurePreserving.ae_eq_comp (hPae j.val.1).ae_eq_mk)
    filter_upwards [H,hWae] with x hx hw
    rw [hx]
    congr 1
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hw]
  rwa [← hFinal]

end Green17.PhaseHaar
end

-- Green17/ComplexWitnessRealization.lean
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 SymmetricChaos

 
noncomputable def complexWitnessRealPart {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (b : Bool) (x : Fin n → Fin 3) : ℝ :=
  if b then (f x).im else (f x).re

theorem complexWitnessRealPart_coeff {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (b : Bool) (k : Fin n → Fin 3) :
    ternaryWordCoeff (complexWitnessRealPart f b) k =
      complexWitnessRealPart (complexTernaryCoeff f) b k := by
  cases b
  · simp only [complexWitnessRealPart,Bool.false_eq_true,ite_false]
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.re_sum,Complex.re_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [complexWitnessRealPart,Complex.mul_re,mul_assoc]
  · simp only [complexWitnessRealPart,ite_true]
    unfold complexTernaryCoeff finiteWeightedInner ternaryWordCoeff
    simp only [Complex.im_sum,Complex.im_ofReal_mul,complexTernaryMode]
    apply Finset.sum_congr rfl
    intro x _
    rw [show star (ternaryWordScore k x : ℂ) = (ternaryWordScore k x : ℂ) from Complex.conj_ofReal _]
    simp [complexWitnessRealPart,Complex.mul_im,mul_assoc]

theorem complexWitnessRealPart_degree {n : ℕ} (d : ℕ)
    (f : (Fin n → Fin 3) → ℂ) (b : Bool)
    (h : ∀ k, d < ternaryWordDegree k → complexTernaryCoeff f k = 0)
    (k : Fin n → Fin 3) (hk : d < siteModeDegree k) :
    ternaryWordCoeff (complexWitnessRealPart f b) k = 0 := by
  have hz : complexTernaryCoeff f k = 0 := h k (by
    simpa only [siteModeDegree,ternaryWordDegree,Fintype.card_subtype] using hk)
  rw [complexWitnessRealPart_coeff]
  cases b <;> simp [complexWitnessRealPart,hz]

theorem complexWitnessRealPart_energy {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (b : Bool) :
    (∑ k, (ternaryWordCoeff (complexWitnessRealPart f b) k)^2) ≤
      CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight) f := by
  rw [← ternaryWordCoeff_parseval,CharacteristicQuantization.energy]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ ((CharacteristicRefinement.ternaryWordMass_mem n).1 x)
  rw [← sq_abs (complexWitnessRealPart f b x)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  cases b
  · simpa [complexWitnessRealPart] using Complex.abs_re_le_norm (f x)
  · simpa [complexWitnessRealPart] using Complex.abs_im_le_norm (f x)

theorem ternaryDegreeProject_high_zero {n : ℕ} (d : ℕ)
    (f : (Fin n → Fin 3) → ℂ) (k : Fin n → Fin 3) (h : d < ternaryWordDegree k) :
    complexTernaryCoeff (ternaryDegreeProject d f) k = 0 := by
  unfold complexTernaryCoeff
  rw [ternaryProject_inner_mode,ite_eq_right (not_le.mpr h)]

theorem ternaryDegreeProject_eq_of_high_zero {n : ℕ} (d : ℕ)
    (f : (Fin n → Fin 3) → ℂ)
    (h : ∀ k, d < ternaryWordDegree k → complexTernaryCoeff f k = 0) :
    ternaryDegreeProject d f = f := by
  funext x
  apply Complex.ext
  · have he : (f x).re = _ := ternaryWordScore_expansion (complexWitnessRealPart f false) x
    rw [he]
    simp only [ternaryDegreeProject,Complex.re_sum,complexTernaryMode,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [complexWitnessRealPart_coeff]
    by_cases hk : ternaryWordDegree k ≤ d
    · simp [complexWitnessRealPart,hk]
    · simp [complexWitnessRealPart,hk,h k (lt_of_not_ge hk)]
  · have he : (f x).im = _ := ternaryWordScore_expansion (complexWitnessRealPart f true) x
    rw [he]
    simp only [ternaryDegreeProject,Complex.im_sum,complexTernaryMode,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rw [complexWitnessRealPart_coeff]
    by_cases hk : ternaryWordDegree k ≤ d
    · simp [complexWitnessRealPart,hk]
    · simp [complexWitnessRealPart,hk,h k (lt_of_not_ge hk)]

theorem jointHybridPolynomial_allTernary_witness {n : ℕ}
    (f : (Fin n → Fin 3) → ℂ) (b : Bool) (j : Fin 3)
    (x : Fin n → ternaryPhaseSupport) :
    jointHybridPolynomial (fun _ : Fin n => false) j (ternaryWordCoeff (complexWitnessRealPart f b)) x =
      complexWitnessRealPart f b (fun i => (x i).val j) := by
  exact (ternaryWordScore_expansion (complexWitnessRealPart f b) _).symm

end Green17.PhaseHaar
end

-- Green17/EncodedComplexWitnesses.lean
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17 SymmetricChaos CharacteristicRefinement

variable {J : Type*} [Encodable J] {N : ℕ → ℕ}

noncomputable def encodedComplexWitnessCoefficients
    (V : J → ∀ i, TWord (N i) → ℂ) (a i : ℕ) (k : TWord (N i)) : ℝ :=
  ((Encodable.decode (α := J × Bool) a).elim 0
    (fun j => ternaryWordCoeff (complexWitnessRealPart (V j.1 i) j.2) k))

def encodedComplexWitnessDegrees (d : J → ℕ) (a : ℕ) : ℕ :=
  (Encodable.decode (α := J × Bool) a).elim 0 (fun j => d j.1)

theorem encodedComplexWitnessCoefficients_high_zero
    (V : J → ∀ i, TWord (N i) → ℂ) (d : J → ℕ)
    (hD : ∀ j i k, d j < ternaryWordDegree k → complexTernaryCoeff (V j i) k = 0)
    (a i : ℕ) (k : TWord (N i))
    (hk : encodedComplexWitnessDegrees d a < siteModeDegree k) :
    encodedComplexWitnessCoefficients V a i k = 0 := by
  unfold encodedComplexWitnessCoefficients encodedComplexWitnessDegrees at *
  cases h : Encodable.decode (α := J × Bool) a with
  | none => rfl
  | some j =>
    rw [h] at hk
    exact complexWitnessRealPart_degree _ _ _ (hD j.1 i) _ hk

theorem encodedComplexWitnessCoefficients_energy
    (V : J → ∀ i, TWord (N i) → ℂ)
    (hE : ∀ j i, CharacteristicQuantization.energy (tensorWordMass ternaryNoiseWeight) (V j i) ≤ 1)
    (a i : ℕ) :
    (∑ k, (encodedComplexWitnessCoefficients V a i k)^2) ≤ (1 : ℝ)^2 := by
  unfold encodedComplexWitnessCoefficients
  cases h : Encodable.decode (α := J × Bool) a with
  | none => simp
  | some j =>
    simpa using (complexWitnessRealPart_energy (V j.1 i) j.2).trans (hE j.1 i)

theorem encodedComplexWitnessCoefficients_read
    (V : J → ∀ i, TWord (N i) → ℂ) (q : J) (b : Bool) (i : ℕ) (j : Fin 3)
    (x : Fin (N i) → ternaryPhaseSupport) :
    jointHybridPolynomial (fun _ : Fin (N i) => false) j
      (encodedComplexWitnessCoefficients V (Encodable.encode (q,b)) i) x =
        complexWitnessRealPart (V q i) b (fun t => (x t).val j) := by
  have H : encodedComplexWitnessCoefficients V (Encodable.encode (q,b)) i =
      ternaryWordCoeff (complexWitnessRealPart (V q i) b) := by
    funext k
    simp [encodedComplexWitnessCoefficients,Encodable.encodek]
  rw [H]
  exact jointHybridPolynomial_allTernary_witness (V q i) b j x

end Green17.PhaseHaar
end
