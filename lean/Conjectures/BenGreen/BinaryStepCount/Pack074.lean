import Mathlib.MeasureTheory.Integral.Bochner.Set
import Conjectures.BenGreen.BinaryStepCount.Pack003
import Conjectures.BenGreen.BinaryStepCount.Pack007
import Conjectures.BenGreen.BinaryStepCount.Pack017
import Conjectures.BenGreen.BinaryStepCount.Pack035
import Conjectures.BenGreen.BinaryStepCount.Pack038
import Conjectures.BenGreen.BinaryStepCount.Pack055
import Conjectures.BenGreen.BinaryStepCount.Pack060

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/WeakExactRelations.lean
section
open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction BigOperators
namespace Green17.SymmetricChaos

 
theorem weakLimit_continuous_zero_ae {I E : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (U : Filter I) [U.NeBot] (ν : I → ProbabilityMeasure E) (ν₀ : ProbabilityMeasure E)
    (hv : Tendsto ν U (𝓝 ν₀)) (f : E → ℝ) (hf : Continuous f)
    (h₀ : ∀ᶠ i in U, f =ᵐ[(ν i : Measure E)] 0) : f =ᵐ[(ν₀ : Measure E)] 0 := by
  let F (x : E) := min |f x| 1
  have hF : Continuous F := hf.abs.min continuous_const
  have hpos (x : E) : 0 ≤ F x := le_min (abs_nonneg _) zero_le_one
  have hle (x : E) : F x ≤ 1 := min_le_right _ _
  let g : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨F,hF⟩ 2 (fun a b => by
    rw [Real.dist_eq]
    change |F a - F b| ≤ 2
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hpos a),abs_of_nonneg (hpos b)]; linarith [hle a,hle b]))
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mp hv g
  have hZ : (fun i => ∫ x, g x ∂(ν i : Measure E)) =ᶠ[U] fun _ => 0 := by
    filter_upwards [h₀] with i hi
    rw [← integral_zero]
    apply integral_congr_ae
    filter_upwards [hi] with x hx
    change min |f x| 1 = 0
    rw [show f x = 0 from hx, abs_zero, min_eq_left zero_le_one]
  have hI : (∫ x, F x ∂(ν₀ : Measure E)) = 0 :=
    tendsto_nhds_unique (hG.congr' hZ) tendsto_const_nhds
  have hFi : Integrable F (ν₀ : Measure E) :=
    (integrable_const (1:ℝ)).mono' hF.measurable.aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hpos x)]; exact hle x)
  have H := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hpos) hFi).1 hI
  filter_upwards [H] with x hx
  change min |f x| 1 = 0 at hx
  by_contra h
  exact (ne_of_gt (lt_min (abs_pos.mpr h) zero_lt_one)) hx

end Green17.SymmetricChaos
end

-- Green17/CountableVectorRelations.lean
section
open MeasureTheory Filter
open scoped Topology BigOperators
namespace Green17.SymmetricChaos

variable {I Ω₀ J : Type*} [MeasurableSpace Ω₀] [Fintype J] [DecidableEq J]
variable {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
variable (U : Filter I) (ν : ∀ i, ProbabilityMeasure (Ω i)) (ν₀ : ProbabilityMeasure Ω₀)
variable (f : ∀ i, ℕ → Ω i →₂[(ν i : Measure (Ω i))] ℝ)
variable (g : ℕ → Ω₀ →₂[(ν₀ : Measure Ω₀)] ℝ)

theorem group_finite_coefficients {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (e : J → ℕ) (γ : J → ℝ) (x : ℕ → M) :
    (∑ j, γ j • x (e j)) = ∑ r ∈ Finset.univ.image e,
      (∑ j ∈ Finset.univ.filter (fun j => e j = r), γ j) • x r := by
  classical
  simp_rw [Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.image e) (fun j _ => Finset.mem_image_of_mem e (Finset.mem_univ j))
    (fun j => γ j • x (e j))]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.1 hj).2]

theorem countableVectorLaw_tendsto (e : J → ℕ) (R : ℕ → ℝ) (hR : ∀ i j, ‖f i j‖ ≤ R j)
    (h : ∀ (s : Finset ℕ) (c : ℕ → ℝ), Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j ∈ s, c j • f i j) x) ∂(ν i : Measure (Ω i))) U
      (𝓝 (∫ x, smoothPhase 1 ((∑ j ∈ s, c j • g j) x) ∂(ν₀ : Measure Ω₀)))) :
    Tendsto (fun i => lpVectorLaw (ν i : Measure (Ω i)) (fun j => f i (e j))) U
      (𝓝 (lpVectorLaw (ν₀ : Measure Ω₀) (fun j => g (e j)))) := by
  classical
  refine lpVectorLaw_tendsto U ν ν₀ _ _ (∑ j : J, (R (e j))^2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun i => ?_) ?_
  · exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hR i (e j)) 2
  · intro γ
    simp_rw [group_finite_coefficients e γ]
    exact h (Finset.univ.image e) _

 
theorem countableVector_relation_ae [U.NeBot] (e : J → ℕ)
    (R : ℕ → ℝ) (hR : ∀ i j, ‖f i j‖ ≤ R j)
    (h : ∀ (s : Finset ℕ) (c : ℕ → ℝ), Tendsto
      (fun i => ∫ x, smoothPhase 1 ((∑ j ∈ s, c j • f i j) x) ∂(ν i : Measure (Ω i))) U
      (𝓝 (∫ x, smoothPhase 1 ((∑ j ∈ s, c j • g j) x) ∂(ν₀ : Measure Ω₀))))
    (φ : EuclideanSpace ℝ J → ℝ) (hφ : Continuous φ)
    (he : ∀ᶠ i in U, φ ∘ lpVectorRead (ν i : Measure (Ω i)) (fun j => f i (e j))
       =ᵐ[(ν i : Measure (Ω i))] 0) :
    φ ∘ lpVectorRead (ν₀ : Measure Ω₀) (fun j => g (e j)) =ᵐ[(ν₀ : Measure Ω₀)] 0 := by
  have hv := countableVectorLaw_tendsto U ν ν₀ f g e R hR h
  have hMeas : MeasurableSet {x | φ x = 0} := measurableSet_eq_fun hφ.measurable measurable_const
  have H := weakLimit_continuous_zero_ae U _ _ hv φ hφ (by
    filter_upwards [he] with i hi
    exact (ae_map_iff (aemeasurable_lpVectorRead _ _) hMeas).2 hi)
  exact ae_of_ae_map (aemeasurable_lpVectorRead _ _) H

end Green17.SymmetricChaos
end

-- Green17/PhysicalFiniteCoefficientSplit.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {m n : ℕ}

def physicalHeadSlice (c : (Fin (m+n) → Fin 3) → ℝ) (h : Fin m → Fin 3)
    (t : Fin n → Fin 3) : ℝ := c (appendWord h t)

theorem physicalHeadSlice_energy (c : (Fin (m+n) → Fin 3) → ℝ) :
    (∑ h : Fin m → Fin 3, ∑ t : Fin n → Fin 3, (physicalHeadSlice c h t)^2) = ∑ v, (c v)^2 := by
  rw [← Fintype.sum_prod_type (fun p : (Fin m → Fin 3) × (Fin n → Fin 3) =>
    (physicalHeadSlice c p.1 p.2)^2)]
  exact Fintype.sum_equiv appendWordEquiv _ _ (fun _ => rfl)

theorem product_mode_append_split (f : Fin (m+n) → Fin 3 → ℝ)
    (h : Fin m → Fin 3) (t : Fin n → Fin 3) :
    (∏ j, f j (appendWord h t j)) =
      (∏ i : Fin m, f (finSumFinEquiv (.inl i)) (h i)) *
      (∏ i : Fin n, f (finSumFinEquiv (.inr i)) (t i)) := by
  classical
  calc
    _ = ∏ j : Fin m ⊕ Fin n, f (finSumFinEquiv j) (Sum.elim h t j) := by
      apply Fintype.prod_equiv finSumFinEquiv.symm
      intro i
      obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
      cases j <;> simp [appendWord]
    _ = _ := by
      rw [Fintype.prod_sum_type]
      rfl

 
theorem physicalHeadSlice_expansion (f : Fin (m+n) → Fin 3 → ℝ)
    (c : (Fin (m+n) → Fin 3) → ℝ) :
    (∑ v, c v * ∏ j, f j (v j)) =
      ∑ h : Fin m → Fin 3, (∏ i : Fin m, f (finSumFinEquiv (.inl i)) (h i)) *
        (∑ t : Fin n → Fin 3, physicalHeadSlice c h t *
          ∏ i : Fin n, f (finSumFinEquiv (.inr i)) (t i)) := by
  calc
    _ = ∑ p : (Fin m → Fin 3) × (Fin n → Fin 3),
          c (appendWord p.1 p.2) * ∏ j, f j (appendWord p.1 p.2 j) :=
        Fintype.sum_equiv appendWordEquiv.symm _ _ (fun v => by
          change c v * (∏ j, f j (v j)) = c (appendWordEquiv (appendWordEquiv.symm v)) *
            ∏ j, f j (appendWordEquiv (appendWordEquiv.symm v) j)
          rw [Equiv.apply_symm_apply])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [product_mode_append_split,physicalHeadSlice]
      ring

end Green17.PhaseHaar
end

-- Green17/GaussianSitePolynomialRead.lean
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable {I : Type*} (S : I → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

 
theorem siteGaussianPolynomialL2_ae (d : ℕ)
    (c : ∀ i, (S i → Fin 3) → ℝ) (i : I)
    (hc : ∀ w, d < siteModeDegree w → c i w = 0) :
    (siteGaussianPolynomialL2 S d c i : (S i × Fin 2 → ℝ) → ℝ)
      =ᵐ[std (S i × Fin 2)] fun x => ∑ w, c i w * siteGaussianMode w x := by
  classical
  unfold siteGaussianPolynomialL2
  refine (Lp.coeFn_finsetSum Finset.univ _).trans ((eventuallyEq_sum (fun w _ =>
    (Lp.coeFn_smul _ _).trans ((siteGaussianModeArray_ae w.val).fun_comp (fun x => c i w.val * x)))).trans ?_)
  exact Filter.Eventually.of_forall fun x => by
    rw [Finset.sum_apply]
    change (∑ w : {w : S i → Fin 3 // siteModeDegree w ≤ d}, c i w.val * siteGaussianMode w.val x) = _
    have he := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (S i → Fin 3)))
      (p := fun w => siteModeDegree w ≤ d) (fun w => c i w * siteGaussianMode w x)
    rw [Finset.subtype_univ] at he
    rw [he]
    exact Finset.sum_subset (Finset.filter_subset _ _) (fun w _ hw => by
      rw [hc _ (Nat.lt_of_not_ge (fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))),zero_mul])

theorem physicalHeadSlice_degree_tail_le {m n : ℕ} (h : Fin m → Fin 3) (t : Fin n → Fin 3) :
    siteModeDegree t ≤ siteModeDegree (appendWord h t) := by
  apply Fintype.card_le_of_injective (fun u : {i // t i ≠ 0} =>
    (⟨finSumFinEquiv (.inr u.val),by simpa [appendWord] using u.property⟩ :
      {i // appendWord h t i ≠ 0}))
  intro u v huv
  exact Subtype.ext (Sum.inr.inj (finSumFinEquiv.injective (congrArg Subtype.val huv)))

theorem physicalHeadSlice_single_energy_le {m n : ℕ}
    (c : (Fin (m+n) → Fin 3) → ℝ) (h : Fin m → Fin 3) :
    (∑ t, (physicalHeadSlice c h t)^2) ≤ ∑ w, (c w)^2 := by
  rw [← physicalHeadSlice_energy c]
  exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun t _ => sq_nonneg _) (Finset.mem_univ h)

end Green17.PhaseHaar
end

-- Green17/PhysicalComplementSlices.lean
section
open MeasureTheory Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ)

def physicalSplice {m i : ℕ} (h : Fin m → Fin 3)
    (t : physicalTailSites N m i → Fin 3) (s : Fin (N i)) : Fin 3 :=
  if hs : s.val < m then h ⟨s.val,hs⟩ else t ⟨s,Nat.le_of_not_gt hs⟩

theorem physicalSplice_tail {m i : ℕ} (h : Fin m → Fin 3)
    (t : physicalTailSites N m i → Fin 3) (s : physicalTailSites N m i) :
    physicalSplice N h t s.val = t s := by
  rw [physicalSplice,dite_eq_right (Nat.not_lt_of_ge s.property)]

theorem physicalSplice_injective {m i : ℕ} (h : Fin m → Fin 3) :
    Function.Injective (physicalSplice N (i := i) h) := by
  intro t u he
  funext s
  have H := congrFun he s.val
  rwa [physicalSplice_tail,physicalSplice_tail] at H

theorem physicalSplice_tail_degree_le {m i : ℕ} (h : Fin m → Fin 3)
    (t : physicalTailSites N m i → Fin 3) :
    siteModeDegree t ≤ siteModeDegree (physicalSplice N h t) := by
  apply Fintype.card_le_of_injective (fun u : {s // t s ≠ 0} =>
    (⟨u.val.val,by simpa only [physicalSplice_tail] using u.property⟩ :
      {s // physicalSplice N h t s ≠ 0}))
  intro u v huv
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun x : {s : Fin (N i) // physicalSplice N h t s ≠ 0} => x.val) huv

def physicalComplementSlice
    (c : ∀ i, (Fin (N i) → Fin 3) → ℝ) {m : ℕ} (h : Fin m → Fin 3) (i : ℕ)
    (t : physicalTailSites N m i → Fin 3) : ℝ :=
  c i (physicalSplice N h t)

theorem physicalComplementSlice_energy
    (c : ∀ i, (Fin (N i) → Fin 3) → ℝ) {m : ℕ} (h : Fin m → Fin 3) (i : ℕ) :
    (∑ t, (physicalComplementSlice N c h i t)^2) ≤ ∑ w, (c i w)^2 := by
  classical
  let e : (physicalTailSites N m i → Fin 3) ↪ (Fin (N i) → Fin 3) :=
    ⟨_,physicalSplice_injective N (i := i) h⟩
  change (∑ t, (c i (e t))^2) ≤ _
  have he := Finset.sum_map Finset.univ e (fun w => (c i w)^2)
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

end Green17.PhaseHaar
end

-- Green17/PhysicalSliceGaussianLimits.lean
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ)
variable (h : ∀ m, ℕ → Fin m → Fin 3)
variable (d : ℕ → ℕ)

noncomputable def physicalComplementSliceL2 (m r i : ℕ) :
    (LocalComplementSpace N m i → ℝ) →₂[std (LocalComplementSpace N m i)] ℝ :=
  siteGaussianPolynomialL2 (fun i => physicalTailSites N m i) (d r)
    (physicalComplementSlice N (c r) (h m r)) i

theorem physicalComplementSliceL2_graded (m r : ℕ) :
    UniformlyGraded (LocalComplementSpace N m) (physicalComplementSliceL2 N c h d m r) :=
  siteGaussianPolynomial_uniformlyGraded _ _ _

theorem physicalComplementSliceL2_bound
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) (m r i : ℕ) :
    ‖physicalComplementSliceL2 N c h d m r i‖ ≤ R r := by
  classical
  have H : ‖physicalComplementSliceL2 N c h d m r i‖^2 ≤ (R r)^2 := by
    unfold physicalComplementSliceL2
    rw [siteGaussianPolynomial_energy]
    refine le_trans ?_ ((physicalComplementSlice_energy N (c r) (h m r) i).trans (hR r i))
    have he := Finset.sum_subtype_eq_sum_filter
      (s := (Finset.univ : Finset (physicalTailSites N m i → Fin 3)))
      (p := fun w => siteModeDegree w ≤ d r)
      (fun w => (physicalComplementSlice N (c r) (h m r) i w)^2)
    rw [Finset.subtype_univ] at he
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  nlinarith [hR0 r, norm_nonneg (physicalComplementSliceL2 N c h d m r i)]

theorem physicalComplementSliceL2_ae
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0) (m r i : ℕ) :
    (physicalComplementSliceL2 N c h d m r i : (LocalComplementSpace N m i → ℝ) → ℝ)
      =ᵐ[std (LocalComplementSpace N m i)] fun x =>
        ∑ w, physicalComplementSlice N (c r) (h m r) i w * siteGaussianMode w x := by
  unfold physicalComplementSliceL2
  refine siteGaussianPolynomialL2_ae (fun i => physicalTailSites N m i) (d r)
    (physicalComplementSlice N (c r) (h m r)) i ?_
  intro w hw
  exact hd r i _ (hw.trans_le (physicalSplice_tail_degree_le N (h m r) w))

set_option maxHeartbeats 800000 in

 
theorem physicalSlices_jointPhase_limit
    (hN : ∀ i, 0 < N i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2)
    (q : ℕ → ℕ × ℕ × Fin 3) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (b m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (b m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (complementRoleCoordinates (q r).1 (q r).2.2)
        (ν : Measure (ℕ → ℝ)))) ∧
      ∀ (s : Finset ℕ) (β : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t
          ((∑ r ∈ s, β r • complementPhysicalRole N (physicalComplementSliceL2 N c h d) (q r).1 (q r).2.1 (q r).2.2 i) x)
          ∂std (FullAtomSpace N i)) (U : Filter ℕ)
          (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, β r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))) :=
  globalComplement_jointPhase_limit N hN U (physicalComplementSliceL2 N c h d) hU
    (physicalComplementSliceL2_graded N c h d) (fun _ r => R r)
    (fun m r i => physicalComplementSliceL2_bound N c h d R hR0 hR m r i) q

end Green17.PhaseHaar
end

-- Green17/PhysicalRawRoleRead.lean
section
open MeasureTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

theorem gradeOneCoordinateL2_ae {A : Type*} [Fintype A] [DecidableEq A] (v : A) :
    (chaosL2 (gradeOneCoordinate v).val.ofLp : (A → ℝ) → ℝ)
      =ᵐ[std A] fun x => x v := by
  let e : Fin 1 ↪ A := ⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _⟩
  have H := chaosL2_coefficients_ae (gradeOneCoordinate v).val.ofLp
  filter_upwards [H] with x hx
  rw [hx]
  change chaos (Pi.single (e : Fin 1 → A) (1:ℝ)) x = _
  rw [singleArray_chaos_injective_word]
  simp [e]
  rfl

set_option maxHeartbeats 900000 in
theorem globalPhysicalRawRoleL2_ae (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
    (p : (ℕ × Fin 2) × Fin 3) (i : ℕ) :
    (globalPhysicalRawRoleL2 N hN p i : (FullAtomSpace N i → ℝ) → ℝ)
      =ᵐ[std (FullAtomSpace N i)] fun x =>
        ((ternaryRoleSite (Fin (N i)) p.2)ᵀ *ᵥ x) (globalPhysicalSite N hN p.1.1 i,p.1.2) := by
  let f := std_roleProjection_measurePreserving (ternaryRoleSite (Fin (N i)) p.2)
    (ternaryRoleSite_isometry p.2)
  exact (Lp.coeFn_compMeasurePreserving _ f).trans
    (f.quasiMeasurePreserving.ae_eq_comp (gradeOneCoordinateL2_ae _))

end Green17.PhaseHaar
end

