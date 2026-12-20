import Conjectures.BenGreen.BinaryStepCount.Pack074

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/PhysicalSliceRoleRead.lean
section
open MeasureTheory Filter Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ)
variable (h : ∀ m, ℕ → Fin m → Fin 3)
variable (d : ℕ → ℕ)

theorem roleGaussianPullback_reads {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : Matrix B A ℝ) (hM : Mᵀ * M = 1)
    (p : (A → ℝ) →₂[std A] ℝ) (g : (A → ℝ) → ℝ)
    (hp : (p : (A → ℝ) → ℝ) =ᵐ[std A] g) :
    (roleGaussianPullback M hM p : (B → ℝ) → ℝ) =ᵐ[std B] fun x => g (Mᵀ *ᵥ x) := by
  let f := std_roleProjection_measurePreserving M hM
  exact (Lp.coeFn_compMeasurePreserving p f).trans (f.quasiMeasurePreserving.ae_eq_comp hp)

theorem complementPhysicalRole_reads
    (X : ∀ m r i : ℕ, (LocalComplementSpace N m i → ℝ) →₂[std (LocalComplementSpace N m i)] ℝ)
    (m r i : ℕ) (j : Fin 3) (g : (LocalComplementSpace N m i → ℝ) → ℝ)
    (hp : (X m r i : (LocalComplementSpace N m i → ℝ) → ℝ) =ᵐ[std (LocalComplementSpace N m i)] g) :
    (complementPhysicalRole N X m r j i : (FullAtomSpace N i → ℝ) → ℝ)
    =ᵐ[std (FullAtomSpace N i)] fun x =>
      g ((physicalComplementMatrix N m i)ᵀ *ᵥ ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x)) := by
  have hg := roleGaussianPullback_reads (physicalComplementMatrix N m i)
    (physicalComplementMatrix_isometry N m i) _ _ hp
  exact roleGaussianPullback_reads (ternaryRoleSite (Fin (N i)) j) (ternaryRoleSite_isometry j) _ _ hg

theorem physicalSliceRoleRead_ae
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0) (m r i : ℕ) (j : Fin 3) :
    (complementPhysicalRole N (physicalComplementSliceL2 N c h d) m r j i :
      (FullAtomSpace N i → ℝ) → ℝ) =ᵐ[std (FullAtomSpace N i)] fun x =>
        ∑ w, physicalComplementSlice N (c r) (h m r) i w * siteGaussianMode w
          ((physicalComplementMatrix N m i)ᵀ *ᵥ ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x)) := by
  have hr := complementPhysicalRole_reads N (physicalComplementSliceL2 N c h d) m r i j
    (fun x => ∑ w, physicalComplementSlice N (c r) (h m r) i w * siteGaussianMode w x)
    (physicalComplementSliceL2_ae N c h d hd m r i)
  with_reducible exact hr

end Green17.PhaseHaar
end

-- Green17/PhysicalSliceExpansion.lean
section
open MeasureTheory Matrix
open scoped BigOperators
namespace Green17.PhaseHaar

variable (N : ℕ → ℕ) {m i : ℕ}

def physicalSiteSplit (hm : m ≤ N i) :
    Fin (N i) ≃ Fin m ⊕ physicalTailSites N m i where
  toFun s := if hs : s.val < m then .inl ⟨s.val,hs⟩ else .inr ⟨s,Nat.le_of_not_gt hs⟩
  invFun := Sum.elim (Fin.castLE hm) Subtype.val
  left_inv s := by
    by_cases hs : s.val < m
    · simp only [dite_eq_left hs,Sum.elim_inl]; exact Fin.ext rfl
    · simp only [dite_eq_right hs,Sum.elim_inr]
  right_inv := by
    intro a
    cases a with
    | inl a =>
      change (if hs : (Fin.castLE hm a).val < m then
          Sum.inl (⟨(Fin.castLE hm a).val,hs⟩ : Fin m)
        else Sum.inr (⟨Fin.castLE hm a,Nat.le_of_not_gt hs⟩ : physicalTailSites N m i)) = Sum.inl a
      have ha : (Fin.castLE hm a).val < m := a.isLt
      rw [dite_eq_left ha]
      exact congrArg Sum.inl (Fin.ext rfl)
    | inr b =>
      change (if hs : b.val.val < m then
          Sum.inl (⟨b.val.val,hs⟩ : Fin m)
        else Sum.inr (⟨b.val,Nat.le_of_not_gt hs⟩ : physicalTailSites N m i)) = Sum.inr b
      have hb : ¬b.val.val < m := Nat.not_lt_of_ge b.property
      rw [dite_eq_right hb]

def physicalWordSpliceEquiv (hm : m ≤ N i) :
    ((Fin m → Fin 3) × (physicalTailSites N m i → Fin 3)) ≃ (Fin (N i) → Fin 3) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (Equiv.arrowCongr (physicalSiteSplit N hm).symm (Equiv.refl _))

theorem physicalWordSpliceEquiv_apply (hm : m ≤ N i)
    (h : Fin m → Fin 3) (t : physicalTailSites N m i → Fin 3) :
    physicalWordSpliceEquiv N hm (h,t) = physicalSplice N h t := by
  funext s
  change Sum.elim h t (physicalSiteSplit N hm s) = _
  by_cases hs : s.val < m <;> simp [physicalSiteSplit,physicalSplice,hs]

theorem physicalSplice_prod (hm : m ≤ N i) (f : Fin (N i) → Fin 3 → ℝ)
    (h : Fin m → Fin 3) (t : physicalTailSites N m i → Fin 3) :
    (∏ s, f s (physicalSplice N h t s)) =
      (∏ a, f (Fin.castLE hm a) (h a)) * (∏ b : physicalTailSites N m i, f b.val (t b)) := by
  calc
    _ = ∏ s : Fin m ⊕ physicalTailSites N m i,
        f ((physicalSiteSplit N hm).symm s) (Sum.elim h t s) := by
      apply Fintype.prod_equiv (physicalSiteSplit N hm)
      intro s
      rw [Equiv.symm_apply_apply]
      exact congrArg (f s) (congrFun (physicalWordSpliceEquiv_apply N hm h t).symm s)
    _ = _ := by rw [Fintype.prod_sum_type]; rfl

 
theorem physicalSplice_polynomial (hm : m ≤ N i)
    (c : ∀ i, (Fin (N i) → Fin 3) → ℝ) (f : Fin (N i) → Fin 3 → ℝ) :
    (∑ w, c i w * ∏ s, f s (w s)) =
      ∑ h : Fin m → Fin 3, (∏ a, f (Fin.castLE hm a) (h a)) *
        (∑ t : physicalTailSites N m i → Fin 3,
          physicalComplementSlice N c h i t * ∏ b : physicalTailSites N m i, f b.val (t b)) := by
  calc
    _ = ∑ p : (Fin m → Fin 3) × (physicalTailSites N m i → Fin 3),
      c i (physicalSplice N p.1 p.2) * ∏ s, f s (physicalSplice N p.1 p.2 s) := by
      apply Fintype.sum_equiv (physicalWordSpliceEquiv N hm).symm
      intro w
      obtain ⟨⟨h,t⟩,rfl⟩ := (physicalWordSpliceEquiv N hm).surjective w
      rw [Equiv.symm_apply_apply,physicalWordSpliceEquiv_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [physicalSplice_prod N hm,physicalComplementSlice]
      ring

theorem physicalComplementMatrix_restrict (x : FullRoleSpace N i → ℝ)
    (b : LocalComplementSpace N m i) :
    ((physicalComplementMatrix N m i)ᵀ *ᵥ x) b = x (b.1.val,b.2) := by
  classical
  rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single (b.1.val,b.2)]
  · change (if (b.1.val,b.2) = (b.1.val,b.2) then (1:ℝ) else 0) * _ = _
    simp
  · intro s _ hs
    change (if s = (b.1.val,b.2) then (1:ℝ) else 0) * _ = _
    simp [hs]
  · simp

end Green17.PhaseHaar
end

-- Green17/PhysicalGaussianFlatten.lean
section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable {S B A : Type*} [Fintype S] [Fintype B]

 
theorem std_gaussian_bySite :
    MeasurePreserving (fun (x : S × B → ℝ) s => toLp 2 (fun b => x (s,b)))
      (std (S × B)) (Measure.pi fun _ : S => stdGaussian (EuclideanSpace ℝ B)) := by
  letI : IsProbabilityMeasure (std B) := by unfold std; infer_instance
  let q (x : S × B → ℝ) (s : S) (b : B) := x (s,b)
  have hq : Measurable q := Measurable.of_eval fun s => Measurable.of_eval fun b => measurable_pi_apply (s,b)
  let p (y : S → B → ℝ) (k : S × B) := y k.1 k.2
  have hp : Measurable p := Measurable.of_eval fun k =>
    (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
  have hc : (Measure.pi (fun _ : S => std B)).map p = std (S × B) := by
    refine (Measure.pi_eq fun E hE => ?_).symm
    rw [Measure.map_apply hp (MeasurableSet.pi Set.countable_univ (fun i _ => hE i))]
    have he : p ⁻¹' (Set.univ.pi E) = Set.univ.pi (fun s => Set.univ.pi (fun b => E (s,b))) := by
      ext y
      simp only [Set.mem_preimage,Set.mem_univ_pi,p,Prod.forall]
    rw [he,Measure.pi_pi,Fintype.prod_prod_type]
    simp only [std,Measure.pi_pi]
  have hqc : (std (S × B)).map q = Measure.pi (fun _ : S => std B) := by
    rw [← hc,Measure.map_map hq hp]
    exact Measure.map_id
  have hLp : Measurable (fun x : B → ℝ => toLp 2 x) := (PiLp.continuous_toLp 2 _).measurable
  have hM : Measurable (fun (y : S → B → ℝ) s => toLp 2 (y s)) :=
    Measurable.of_eval fun s => hLp.comp (measurable_pi_apply s)
  refine ⟨hM.comp hq,?_⟩
  change ((std (S × B)).map ((fun (y : S → B → ℝ) s => toLp 2 (y s)) ∘ q)) = _
  have hE : (std B).map (fun x : B → ℝ => toLp 2 x) = stdGaussian (EuclideanSpace ℝ B) :=
    map_pi_eq_stdGaussian
  letI : IsProbabilityMeasure ((std B).map (fun x : B → ℝ => toLp 2 x)) := hE ▸ inferInstance
  rw [← Measure.map_map hM hq,hqc,Measure.pi_map_pi (fun _ => hLp.aemeasurable)]
  simp only [hE]

variable [Fintype A] [DecidableEq S] [DecidableEq B]
theorem siteBlockLift_mulVec_at (M : Matrix B A ℝ)
    (x : S × A → ℝ) (s : S) (b : B) :
    ((siteBlockLift (S := S) M) *ᵥ x) (s,b) = (M *ᵥ fun a => x (s,a)) b := by
  classical
  rw [Matrix.mulVec,dotProduct, Fintype.sum_prod_type]
  simp only [siteBlockLift,Matrix.mulVec,dotProduct]
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs
    simp [Ne.symm hs]
  · simp

end Green17.PhaseHaar
end

-- Green17/PhysicalGaussianPrefixRead.lean
section
open MeasureTheory Filter Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i) {m i : ℕ}

noncomputable def physicalGaussianHeadMode
    (h : Fin m → Fin 3) (j : Fin 3) (x : FullAtomSpace N i → ℝ) : ℝ :=
  ∏ b, if h b = 0 then 1 else globalPhysicalRawRoleL2 N hN ((b.val,siteModeComponent (h b)),j) i x

noncomputable def physicalGaussianFullPolynomial
    (j : Fin 3) (c : (Fin (N i) → Fin 3) → ℝ) (x : FullAtomSpace N i → ℝ) : ℝ :=
  ∑ v, c v * siteGaussianMode v ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x)

 
theorem physicalGaussianPrefixPolynomial_ae (hm : m ≤ N i)
    (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ)
    (H : ∀ m, ℕ → Fin m → Fin 3) (d : ℕ → ℕ)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0) (r₀ : ℕ)
    (r : (Fin m → Fin 3) → ℕ)
    (hc : ∀ h, c (r h) i = c r₀ i) (hh : ∀ h, H m (r h) = h) (j : Fin 3) :
    physicalGaussianFullPolynomial N j (c r₀ i) =ᵐ[std (FullAtomSpace N i)] fun x =>
      ∑ h, physicalGaussianHeadMode N hN h j x *
        complementPhysicalRole N (physicalComplementSliceL2 N c H d) m (r h) j i x := by
  classical
  have hread : ∀ᵐ x ∂std (FullAtomSpace N i), ∀ h : Fin m → Fin 3,
      complementPhysicalRole N (physicalComplementSliceL2 N c H d) m (r h) j i x =
        ∑ w, physicalComplementSlice N (c (r h)) (H m (r h)) i w * siteGaussianMode w
          ((physicalComplementMatrix N m i)ᵀ *ᵥ ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x)) :=
    ae_all_iff.2 (fun h => physicalSliceRoleRead_ae N c H d hd m (r h) i j)
  have hraw : ∀ᵐ x ∂std (FullAtomSpace N i), ∀ (b : Fin m) (k : Fin 2),
      globalPhysicalRawRoleL2 N hN ((b.val,k),j) i x =
        ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x) (Fin.castLE hm b,k) := by
    apply ae_all_iff.2
    intro b
    apply ae_all_iff.2
    intro k
    have he : globalPhysicalSite N hN b.val i = Fin.castLE hm b := by
      rw [globalPhysicalSite,dite_eq_left (b.isLt.trans_le hm)]
      rfl
    filter_upwards [globalPhysicalRawRoleL2_ae N hN ((b.val,k),j) i] with x hx
    change globalPhysicalRawRoleL2 N hN ((b.val,k),j) i x =
      ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x) (globalPhysicalSite N hN b.val i,k) at hx
    rwa [he] at hx
  filter_upwards [hread,hraw] with x hx hr
  let f (s : Fin (N i)) (k : Fin 3) := if k = 0 then 1 else
    ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x) (s,siteModeComponent k)
  change (∑ v, c r₀ i v * ∏ s, f s (v s)) = _
  rw [physicalSplice_polynomial N hm (c r₀) f]
  apply Finset.sum_congr rfl
  intro h _
  rw [hx h,hh h]
  congr 1
  · unfold physicalGaussianHeadMode f
    apply Finset.prod_congr rfl
    intro b _
    rw [hr b (siteModeComponent (h b))]
  · apply Finset.sum_congr rfl
    intro t _
    unfold physicalComplementSlice
    rw [hc h]
    congr 1
    unfold siteGaussianMode f
    apply Finset.prod_congr rfl
    intro b _
    rw [physicalComplementMatrix_restrict]

end Green17.PhaseHaar
end

-- Green17/PhysicalHybridPrefixRead.lean
section
open MeasureTheory Matrix Filter
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) {m i : ℕ}

noncomputable def physicalRawHeadMode (a : Fin m → ternaryPhaseSupport)
    (j : Fin 3) (h : Fin m → Fin 3) : ℝ :=
  ∏ b, ternaryNoiseScore (h b) ((a b).val j)

noncomputable def physicalTernaryPrefixMode (a : Fin m → ternaryPhaseSupport)
    (j : Fin 3) (x : FullAtomSpace N i → ℝ) (s : Fin (N i)) (k : Fin 3) : ℝ :=
  if hs : s.val < m then ternaryNoiseScore k ((a ⟨s.val,hs⟩).val j) else
    if k = 0 then 1 else (((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x) (s,siteModeComponent k))

noncomputable def physicalTernaryPrefixPolynomial (a : Fin m → ternaryPhaseSupport)
    (j : Fin 3) (c : (Fin (N i) → Fin 3) → ℝ) (x : FullAtomSpace N i → ℝ) : ℝ :=
  ∑ w, c w * ∏ s, physicalTernaryPrefixMode N a j x s (w s)

 
theorem physicalTernaryPrefixPolynomial_ae (hm : m ≤ N i)
    (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (H : ∀ m, ℕ → Fin m → Fin 3) (d : ℕ → ℕ)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0) (r₀ : ℕ)
    (r : (Fin m → Fin 3) → ℕ)
    (hc : ∀ h, c (r h) i = c r₀ i) (hh : ∀ h, H m (r h) = h)
    (a : Fin m → ternaryPhaseSupport) (j : Fin 3) :
    physicalTernaryPrefixPolynomial N a j (c r₀ i) =ᵐ[std (FullAtomSpace N i)] fun x =>
      ∑ h, physicalRawHeadMode a j h *
        complementPhysicalRole N (physicalComplementSliceL2 N c H d) m (r h) j i x := by
  classical
  have hread : ∀ᵐ x ∂std (FullAtomSpace N i), ∀ h : Fin m → Fin 3,
      complementPhysicalRole N (physicalComplementSliceL2 N c H d) m (r h) j i x =
        ∑ w, physicalComplementSlice N (c (r h)) (H m (r h)) i w * siteGaussianMode w
          ((physicalComplementMatrix N m i)ᵀ *ᵥ ((ternaryRoleSite (Fin (N i)) j)ᵀ *ᵥ x)) :=
    ae_all_iff.2 (fun h => physicalSliceRoleRead_ae N c H d hd m (r h) i j)
  filter_upwards [hread] with x hx
  unfold physicalTernaryPrefixPolynomial
  rw [physicalSplice_polynomial N hm (c r₀)]
  apply Finset.sum_congr rfl
  intro h _
  rw [hx h,hh h]
  congr 1
  · unfold physicalRawHeadMode
    apply Finset.prod_congr rfl
    intro b _
    unfold physicalTernaryPrefixMode
    have hb : (Fin.castLE hm b).val < m := b.isLt
    rw [dite_eq_left hb]
    rfl
  · apply Finset.sum_congr rfl
    intro t _
    unfold physicalComplementSlice
    rw [hc h]
    congr 1
    unfold siteGaussianMode
    apply Finset.prod_congr rfl
    intro b _
    unfold physicalTernaryPrefixMode
    rw [dite_eq_right (Nat.not_lt_of_ge b.property)]
    rw [physicalComplementMatrix_restrict]

end Green17.PhaseHaar
end

-- Green17/PhysicalPrefixProductLaw.lean
section
open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) {m i : ℕ}
def physicalPrefixMask (m : ℕ) (s : Fin (N i)) : Bool := if s.val < m then false else true

def hybridBlockCast {b c : Bool} (h : b = c) :
    JointHybridBlock b → JointHybridBlock c := h ▸ id

theorem hybridBlockCast_preserving {b c : Bool} (h : b = c) :
    MeasurePreserving (hybridBlockCast h) (jointHybridBlockMeasure b) (jointHybridBlockMeasure c) := by
  cases h
  exact MeasurePreserving.id _

theorem physicalPrefixMask_head (hm : m ≤ N i) (s : Fin m) :
    physicalPrefixMask N m (Fin.castLE hm s) = false := by
  simp [physicalPrefixMask,s.isLt]

theorem physicalPrefixMask_tail (s : physicalTailSites N m i) :
    physicalPrefixMask N m s.val = true := by
  unfold physicalPrefixMask
  exact ite_eq_right (Nat.not_lt_of_ge s.property)

noncomputable def physicalPrefixProductMap (hm : m ≤ N i)
    (z : (Fin m → ternaryPhaseSupport) × (physicalTailSites N m i → EuclideanSpace ℝ ternaryPhaseSupport)) :
      (s : Fin (N i)) → JointHybridBlock (physicalPrefixMask N m s) :=
  MeasurableEquiv.piCongrLeft (fun s => JointHybridBlock (physicalPrefixMask N m s)) (physicalSiteSplit N hm).symm
    ((MeasurableEquiv.sumPiEquivProdPi
      (fun v => JointHybridBlock (physicalPrefixMask N m ((physicalSiteSplit N hm).symm v)))).symm
      ((fun s => hybridBlockCast (physicalPrefixMask_head N hm s).symm (z.1 s)),
      (fun s => hybridBlockCast (physicalPrefixMask_tail N s).symm (z.2 s))))

 
theorem physicalPrefixProductMap_preserving (hm : m ≤ N i) :
    MeasurePreserving (physicalPrefixProductMap N hm)
      ((Measure.pi fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport)).prod
        (Measure.pi fun _ : physicalTailSites N m i => stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)))
      (jointHybridLaw (physicalPrefixMask N m)) := by
  let e := physicalSiteSplit N hm
  let X (s : Fin (N i)) := JointHybridBlock (physicalPrefixMask N m s)
  let μ (s : Fin (N i)) := jointHybridBlockMeasure (physicalPrefixMask N m s)
  let q := measurePreserving_piCongrLeft (α := X) μ e.symm
  let p := measurePreserving_sumPiEquivProdPi_symm (fun v => μ (e.symm v))
  let hL := measurePreserving_pi
    (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    (fun s : Fin m => μ (e.symm (.inl s)))
    (fun s => hybridBlockCast_preserving (physicalPrefixMask_head N hm s).symm)
  let hR := measurePreserving_pi
    (fun _ : physicalTailSites N m i => stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport))
    (fun s : physicalTailSites N m i => μ (e.symm (.inr s)))
    (fun s => hybridBlockCast_preserving (physicalPrefixMask_tail N s).symm)
  exact q.comp (p.comp (hL.prod hR))

theorem roleMode_blockCast {b c : Bool} (h : b = c) (j k : Fin 3) (x : JointHybridBlock b) :
    roleHybridSiteMode c k (jointHybridRole c j (hybridBlockCast h x)) =
      roleHybridSiteMode b k (jointHybridRole b j x) := by cases h; rfl

theorem physicalPrefixProductMap_head (hm : m ≤ N i)
    (z : (Fin m → ternaryPhaseSupport) × (physicalTailSites N m i → EuclideanSpace ℝ ternaryPhaseSupport))
    (s : Fin m) :
    physicalPrefixProductMap N hm z (Fin.castLE hm s) =
      hybridBlockCast (physicalPrefixMask_head N hm s).symm (z.1 s) := by
  unfold physicalPrefixProductMap
  change MeasurableEquiv.piCongrLeft _ (physicalSiteSplit N hm).symm _
      ((physicalSiteSplit N hm).symm (.inl s)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem physicalPrefixProductMap_tail (hm : m ≤ N i)
    (z : (Fin m → ternaryPhaseSupport) × (physicalTailSites N m i → EuclideanSpace ℝ ternaryPhaseSupport))
    (s : physicalTailSites N m i) :
    physicalPrefixProductMap N hm z (s.val) =
      hybridBlockCast (physicalPrefixMask_tail N s).symm (z.2 s) := by
  unfold physicalPrefixProductMap
  change MeasurableEquiv.piCongrLeft _ (physicalSiteSplit N hm).symm _
      ((physicalSiteSplit N hm).symm (.inr s)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

end Green17.PhaseHaar
end

-- Green17/PhysicalPrefixWeakLimit.lean
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable {J : Type*} [Fintype J]
variable {m : ℕ}

noncomputable def physicalPrefixWeakTest
    (role : J → Fin 3) (β : J → ℝ) (t : ℝ) (a : Fin m → ternaryPhaseSupport) :
    EuclideanSpace ℝ (J × (Fin m → Fin 3)) →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => smoothPhase t
      (∑ j, β j * ∑ h, physicalRawHeadMode a (role j) h * z (j,h)),
      by unfold smoothPhase; fun_prop⟩ 2 (fun x y => by
        rw [dist_eq_norm]
        refine (norm_sub_le _ _).trans ?_
        norm_num [smoothPhase_norm])

variable (N : ℕ → ℕ)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ)
variable (H : ∀ m, ℕ → Fin m → Fin 3) (d : ℕ → ℕ)

set_option maxHeartbeats 1000000 in

 
theorem physicalPrefix_integral_tendsto [DecidableEq J]
    (U : Ultrafilter ℕ) (hGrow : ∀ᶠ i in (U : Filter ℕ), m ≤ N i)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2)
    (q : ℕ → ℕ × ℕ × Fin 3) (ν : ProbabilityMeasure (ℕ → ℝ))
    (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
    (hZ : ∀ (s : Finset ℕ) (γ : ℕ → ℝ),
      Tendsto (fun i => ∫ x, smoothPhase 1
          ((∑ r ∈ s, γ r • complementPhysicalRole N (physicalComplementSliceL2 N c H d)
            (q r).1 (q r).2.1 (q r).2.2 i) x) ∂std (FullAtomSpace N i)) (U : Filter ℕ)
        (𝓝 (∫ x, smoothPhase 1 ((∑ r ∈ s, γ r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))))
    (e : (J × (Fin m → Fin 3)) ↪ ℕ) (r : J → (Fin m → Fin 3) → ℕ)
    (base : J → ℕ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ)
    (he : ∀ j h, q (e (j,h)) = (m,r j h,role j))
    (hc : ∀ j h i, c (r j h) i = c (base j) i) (hh : ∀ j h, H m (r j h) = h) :
    let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    Tendsto (fun i => ∫ a, ∫ x, smoothPhase t
      (∑ j, β j * physicalTernaryPrefixPolynomial N a (role j) (c (base j) i) x)
      ∂std (FullAtomSpace N i) ∂μ) (U : Filter ℕ)
      (𝓝 (∫ a, ∫ x, physicalPrefixWeakTest role β t a
        (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun j => Z (e j)) x)
        ∂(ν : Measure (ℕ → ℝ)) ∂μ)) := by
  classical
  let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
  let τ (i : ℕ) : ProbabilityMeasure (FullAtomSpace N i → ℝ) := ⟨std _, by unfold std; infer_instance⟩
  let g i v := complementPhysicalRole N (physicalComplementSliceL2 N c H d)
    (q v).1 (q v).2.1 (q v).2.2 i
  have hg (i v : ℕ) : ‖g i v‖ ≤ R (q v).2.1 := by
    unfold g complementPhysicalRole
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
    exact physicalComplementSliceL2_bound N c H d R hR0 hR _ _ _
  have hW := countableSlice_finiteRaw_integral_tendsto (U : Filter ℕ) τ ν g Z e
    (fun v => R (q v).2.1) hg hZ μ (physicalPrefixWeakTest role β t)
  apply hW.congr'
  filter_upwards [hGrow] with i hi
  apply integral_congr_ae
  filter_upwards [] with a
  apply integral_congr_ae
  have hp := ae_all_iff.2 (fun j : J => physicalTernaryPrefixPolynomial_ae N hi c H d hd
    (base j) (r j) (fun h => hc j h i) (hh j) a (role j))
  filter_upwards [hp] with x hx
  change smoothPhase t
    (∑ j, β j * ∑ h, physicalRawHeadMode a (role j) h * g i (e (j,h)) x) = _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hx j]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  unfold g
  rw [he j h]

end Green17.PhaseHaar
end

-- Green17/PhysicalPrefixExperiment.lean
section
open MeasureTheory ProbabilityTheory WithLp Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) {m i : ℕ}
noncomputable def physicalPrefixGaussianTail (x : FullAtomSpace N i → ℝ)
    (s : physicalTailSites N m i) : EuclideanSpace ℝ ternaryPhaseSupport :=
  toLp 2 (fun b => x (s.val,b))

theorem physicalPrefixGaussianTail_preserving :
    MeasurePreserving (physicalPrefixGaussianTail N (m := m) (i := i))
      (std (FullAtomSpace N i))
      (Measure.pi fun _ : physicalTailSites N m i => stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)) := by
  let μ (_ : Fin (N i)) := stdGaussian (EuclideanSpace ℝ ternaryPhaseSupport)
  let Q (s : Fin (N i)) := s ∈ physicalTailSites N m i
  let h := measurePreserving_piEquivPiSubtypeProd μ Q
  let hF := measurePreserving_fst (μ := Measure.pi fun s : Subtype Q => μ s)
    (ν := Measure.pi fun s : {s // ¬Q s} => μ s)
  exact (hF.comp h).comp std_gaussian_bySite

theorem gaussianRole_literalMode {S : Type*} [Fintype S] [DecidableEq S]
    (j k : Fin 3) (x : S × ternaryPhaseSupport → ℝ) (s : S) :
    roleHybridSiteMode true k (jointHybridRole true j (toLp 2 (fun b => x (s,b)))) =
      if k = 0 then 1 else (((ternaryRoleSite S j)ᵀ *ᵥ x) (s,siteModeComponent k)) := by
  change gaussianPairMode k
    (MeasurableEquiv.finTwoArrow
      (((ternaryRoleGaussianMatrix j)ᵀ) *ᵥ (fun b => x (s,b)))) = _
  rw [ternaryRoleSite,siteBlockLift_transpose,siteBlockLift_mulVec_at]
  fin_cases k <;> simp [gaussianPairMode, siteModeComponent] <;> rfl

 
theorem physicalPrefixExperiment_polynomial (hm : m ≤ N i)
    (a : Fin m → ternaryPhaseSupport) (x : FullAtomSpace N i → ℝ)
    (j : Fin 3) (c : (Fin (N i) → Fin 3) → ℝ) :
    jointHybridPolynomial (physicalPrefixMask N m) j c
      (physicalPrefixProductMap N hm (a, physicalPrefixGaussianTail N x)) =
      physicalTernaryPrefixPolynomial N a j c x := by
  unfold jointHybridPolynomial hybridRowPolynomial physicalTernaryPrefixPolynomial
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  apply Finset.prod_congr rfl
  intro s _
  obtain ⟨u, rfl⟩ := (physicalSiteSplit N hm).symm.surjective s
  cases u with
  | inl s =>
    change roleHybridSiteMode (physicalPrefixMask N m (Fin.castLE hm s)) _
      (jointHybridRole _ j (physicalPrefixProductMap N hm _ (Fin.castLE hm s))) =
      physicalTernaryPrefixMode N a j x (Fin.castLE hm s) (w (Fin.castLE hm s))
    rw [physicalPrefixProductMap_head,roleMode_blockCast]
    unfold physicalTernaryPrefixMode
    have hs : (Fin.castLE hm s).val < m := s.isLt
    rw [dite_eq_left hs]
    rfl
  | inr s =>
    change roleHybridSiteMode (physicalPrefixMask N m s.val) _
      (jointHybridRole _ j (physicalPrefixProductMap N hm _ s.val)) =
      physicalTernaryPrefixMode N a j x s.val (w s.val)
    rw [physicalPrefixProductMap_tail,roleMode_blockCast]
    unfold physicalTernaryPrefixMode
    rw [dite_eq_right (Nat.not_lt_of_ge s.property)]
    exact gaussianRole_literalMode j (w s.val) x s.val

end Green17.PhaseHaar
end

-- Green17/PhysicalPrefixIndex.lean
section
open MeasureTheory Filter
open scoped Topology BigOperators BoundedContinuousFunction
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

def physicalPrefixCoeffIndex {m : ℕ} (r : ℕ) (h : Fin m → Fin 3) : ℕ :=
  Nat.pair r (Encodable.encode h)

def physicalPrefixCoeffHead (m r : ℕ) : Fin m → Fin 3 :=
  (Encodable.decode (α := Fin m → Fin 3) (Nat.unpair r).2).getD (fun _ => 0)

theorem physicalPrefixCoeffIndex_base {m : ℕ} (r : ℕ) (h : Fin m → Fin 3) :
    (Nat.unpair (physicalPrefixCoeffIndex r h)).1 = r := by
  rw [physicalPrefixCoeffIndex,Nat.unpair_pair]

theorem physicalPrefixCoeffIndex_head {m : ℕ} (r : ℕ) (h : Fin m → Fin 3) :
    physicalPrefixCoeffHead m (physicalPrefixCoeffIndex r h) = h := by
  rw [physicalPrefixCoeffHead,physicalPrefixCoeffIndex,Nat.unpair_pair,Encodable.encodek]
  rfl

def physicalPrefixPhaseIndex (v : ℕ) : ℕ × ℕ × Fin 3 :=
  (Encodable.decode (α := ℕ × ℕ × Fin 3) v).getD (0,0,0)

def physicalPrefixSelect {J : Type*} {m : ℕ} (g : J ↪ ℕ × Fin 3) :
    (J × (Fin m → Fin 3)) ↪ ℕ where
  toFun a := Encodable.encode (m,physicalPrefixCoeffIndex (g a.1).1 a.2,(g a.1).2)
  inj' := by
    rintro ⟨a,h⟩ ⟨b,t⟩ he
    have H := Encodable.encode_injective he
    have hr := congrArg (fun v : ℕ × ℕ × Fin 3 => v.2.1) H
    have hj : g a = g b := Prod.ext
      (by simpa only [physicalPrefixCoeffIndex_base] using congrArg (fun x => (Nat.unpair x).1) hr)
      (congrArg (fun v : ℕ × ℕ × Fin 3 => v.2.2) H)
    have ht : h = t := by
      simpa only [physicalPrefixCoeffIndex_head] using congrArg (physicalPrefixCoeffHead m) hr
    exact Prod.ext (g.injective hj) ht

theorem physicalPrefixSelect_decode {J : Type*} {m : ℕ} (g : J ↪ ℕ × Fin 3)
    (j : J) (h : Fin m → Fin 3) :
    physicalPrefixPhaseIndex (physicalPrefixSelect g (j,h)) =
      (m,physicalPrefixCoeffIndex (g j).1 h,(g j).2) := by
  unfold physicalPrefixPhaseIndex physicalPrefixSelect
  change (Encodable.decode (Encodable.encode (m,physicalPrefixCoeffIndex (g j).1 h,(g j).2))).getD _ = _
  rw [Encodable.encodek]
  rfl

end Green17.PhaseHaar
end

-- Green17/PhysicalPrefixExpectation.lean
section
open MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

theorem measurable_roleHybridSiteMode (b : Bool) (k : Fin 3) :
    Measurable (roleHybridSiteMode b k) := by
  cases b
  · exact measurable_of_finite _
  · change Measurable (gaussianPairMode k)
    unfold gaussianPairMode
    split <;> split <;> fun_prop

theorem measurable_jointHybridPolynomial {n : ℕ} (b : Fin n → Bool) (j : Fin 3)
    (c : (Fin n → Fin 3) → ℝ) :
    Measurable (jointHybridPolynomial b j c) := by
  unfold jointHybridPolynomial hybridRowPolynomial
  exact Finset.measurable_sum (f := fun (w : Fin n → Fin 3) (x : (i : Fin n) → JointHybridBlock (b i)) =>
    c w * ∏ s, roleHybridSiteMode (b s) (w s) (jointHybridRole (b s) j (x s))) Finset.univ (fun w _ => measurable_const.mul
    (Finset.measurable_prod (f := fun (s : Fin n) (x : (i : Fin n) → JointHybridBlock (b i)) =>
      roleHybridSiteMode (b s) (w s) (jointHybridRole (b s) j (x s))) Finset.univ fun s _ =>
      (measurable_roleHybridSiteMode (b s) (w s)).comp
        ((measurable_jointHybridRole (b s) j).comp (measurable_pi_apply s))))

variable (N : ℕ → ℕ) {m i : ℕ}

 
theorem physicalPrefixExpectation_eq {J : Type*} [Fintype J] (hm : m ≤ N i)
    (c : J → (Fin (N i) → Fin 3) → ℝ) (role : J → Fin 3) (β : J → ℝ) (t : ℝ) :
    let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
    (∫ y, smoothPhase t (∑ j, β j * jointHybridPolynomial (physicalPrefixMask N m)
      (role j) (c j) y) ∂jointHybridLaw (physicalPrefixMask N m)) =
    (∫ a, ∫ x, smoothPhase t (∑ j, β j * physicalTernaryPrefixPolynomial N a (role j) (c j) x)
      ∂std (FullAtomSpace N i) ∂μ) := by
  let μ := Measure.pi (fun _ : Fin m => (ternaryPhaseProbability : Measure ternaryPhaseSupport))
  let ν := std (FullAtomSpace N i)
  letI : IsProbabilityMeasure ν := by unfold ν std; infer_instance
  let p := (physicalPrefixProductMap_preserving N hm).comp
    ((MeasurePreserving.id μ).prod (physicalPrefixGaussianTail_preserving N))
  let f := fun y => smoothPhase t (∑ j, β j * jointHybridPolynomial (physicalPrefixMask N m)
    (role j) (c j) y)
  have hf : Measurable f := by
    refine (show Continuous (smoothPhase t) from by unfold smoothPhase; fun_prop).measurable.comp ?_
    exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_jointHybridPolynomial _ _ _))
  change (∫ y, f y ∂jointHybridLaw (physicalPrefixMask N m)) = _
  rw [← p.map_eq,integral_map p.aemeasurable hf.aestronglyMeasurable]
  let g := fun z : (Fin m → ternaryPhaseSupport) × (FullAtomSpace N i → ℝ) =>
    f (physicalPrefixProductMap N hm (z.1,physicalPrefixGaussianTail N z.2))
  have hg : Integrable g (μ.prod ν) :=
    (integrable_const (1:ℝ)).mono' (hf.comp p.measurable).aestronglyMeasurable
      (.of_forall fun z => (smoothPhase_norm _ _).le)
  change (∫ z, g z ∂μ.prod ν) = _
  rw [integral_prod g hg]
  simp only [g,f, physicalPrefixExperiment_polynomial]
  rfl

end Green17.PhaseHaar
end

-- Green17/GaussianPrefixCoherence.lean
section
open Filter MeasureTheory WithLp
open scoped BigOperators Topology
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

def globalJointTestDecode (r : ℕ) : GlobalJointTest :=
  (Encodable.decode (α := GlobalJointTest) r).getD (.inl (0,0,0))

theorem globalJointTestDecode_encode (v : GlobalJointTest) :
    globalJointTestDecode (Encodable.encode v) = v := by
  rw [globalJointTestDecode,Encodable.encodek]
  rfl

abbrev PrefixCoherenceIndex (m : ℕ) := Unit ⊕ ((Fin m → Fin 3) ⊕ (Fin m × Fin 2))

def prefixCoherenceRelation (m : ℕ) (z : EuclideanSpace ℝ (PrefixCoherenceIndex m)) : ℝ :=
  z (.inl ()) -
    ∑ h : Fin m → Fin 3,
      (∏ b, if h b = 0 then 1 else z (.inr (.inr (b,siteModeComponent (h b))))) *
      z (.inr (.inl h))

theorem continuous_prefixCoherenceRelation (m : ℕ) : Continuous (prefixCoherenceRelation m) := by
  unfold prefixCoherenceRelation
  apply Continuous.sub
  · fun_prop
  refine continuous_finsetSum _ ?_
  intro h _
  apply Continuous.mul
  · refine continuous_finsetProd (f := fun (b : Fin m) (z : EuclideanSpace ℝ (PrefixCoherenceIndex m)) => if h b = 0 then 1 else z (.inr (.inr (b,siteModeComponent (h b))))) Finset.univ ?_
    intro b _
    by_cases hb : h b = 0
    · simp only [if_pos hb]; exact continuous_const
    · simp only [if_neg hb]; fun_prop
  · fun_prop

def prefixCoherenceCode (m r : ℕ) (j : Fin 3) : PrefixCoherenceIndex m → ℕ
  | .inl _ => Encodable.encode (α := GlobalJointTest)
      (.inl (0,physicalPrefixCoeffIndex r (fun _ : Fin 0 => 0),j))
  | .inr (.inl h) => Encodable.encode (α := GlobalJointTest)
      (.inl (m,physicalPrefixCoeffIndex r h,j))
  | .inr (.inr (b,k)) => Encodable.encode (α := GlobalJointTest) (.inr ((b.val,k),j))

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)

noncomputable def prefixCoherencePhysical (q : ℕ) (i : ℕ) :
    (FullAtomSpace N i → ℝ) →₂[std (FullAtomSpace N i)] ℝ :=
  globalJointPhysicalRole N hN
    (physicalComplementSliceL2 N (fun r => c (Nat.unpair r).1) physicalPrefixCoeffHead
      (fun r => d (Nat.unpair r).1)) (globalJointTestDecode q) i

theorem prefixCoherencePhysical_ae (m r : ℕ) (j : Fin 3) (i : ℕ)
    (hm : m ≤ N i) (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0) :
    (fun x => prefixCoherenceRelation m
      (lpVectorRead (std (FullAtomSpace N i))
        (fun a => prefixCoherencePhysical N hN c d (prefixCoherenceCode m r j a) i) x))
      =ᵐ[std (FullAtomSpace N i)] 0 := by
  let c' (r : ℕ) := c (Nat.unpair r).1
  let d' (r : ℕ) := d (Nat.unpair r).1
  have h0 := physicalGaussianPrefixPolynomial_ae N hN (Nat.zero_le (N i)) c'
    physicalPrefixCoeffHead d' (fun r i w => hd _ _ _) (physicalPrefixCoeffIndex r (fun _ : Fin 0 => 0))
    (physicalPrefixCoeffIndex r) (fun h => by simp only [c',physicalPrefixCoeffIndex_base])
    (fun h => physicalPrefixCoeffIndex_head r h) j
  have hM := physicalGaussianPrefixPolynomial_ae N hN hm c'
    physicalPrefixCoeffHead d' (fun r i w => hd _ _ _) (physicalPrefixCoeffIndex r (fun _ : Fin 0 => 0))
    (physicalPrefixCoeffIndex r) (fun h => by simp only [c',physicalPrefixCoeffIndex_base])
    (fun h => physicalPrefixCoeffIndex_head r h) j
  filter_upwards [h0,hM] with x h0x hMx
  unfold prefixCoherenceRelation lpVectorRead
  change _ - _ = 0
  rw [sub_eq_zero]
  have hf : (∑ h : Fin 0 → Fin 3, physicalGaussianHeadMode N hN h j x *
        complementPhysicalRole N (physicalComplementSliceL2 N c' physicalPrefixCoeffHead d')
          0 (physicalPrefixCoeffIndex r h) j i x) =
      complementPhysicalRole N (physicalComplementSliceL2 N c' physicalPrefixCoeffHead d')
        0 (physicalPrefixCoeffIndex r (fun _ : Fin 0 => 0)) j i x := by
    rw [Fintype.sum_unique]
    unfold physicalGaussianHeadMode
    rw [show (Finset.univ : Finset (Fin 0)) = ∅ by exact Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    congr 4
    exact Subsingleton.elim _ _
  rw [hf] at h0x
  change prefixCoherencePhysical N hN c d _ i x =
    ∑ h : Fin m → Fin 3,
      (∏ b, if h b = 0 then 1 else prefixCoherencePhysical N hN c d _ i x) *
        prefixCoherencePhysical N hN c d _ i x
  simp only [prefixCoherencePhysical,prefixCoherenceCode,globalJointTestDecode_encode,
    globalJointPhysicalRole]
  exact h0x.symm.trans hMx

end Green17.PhaseHaar
end

-- Green17/GlobalGaussianPrefixCoherence.lean
section
open MeasureTheory Filter WithLp
open scoped Topology BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos HermiteProduct

variable (N : ℕ → ℕ) (hN : ∀ i, 0 < N i)
variable (c : ℕ → ∀ i, (Fin (N i) → Fin 3) → ℝ) (d : ℕ → ℕ)

theorem globalPhysicalRawRoleL2_bound (p : (ℕ × Fin 2) × Fin 3) (i : ℕ) :
    ‖globalPhysicalRawRoleL2 N hN p i‖ ≤ 1 := by
  unfold globalPhysicalRawRoleL2
  rw [LinearIsometry.norm_map]
  apply (norm_chaosL2_le _).trans
  rw [wordNorm_eq_toLp_norm]
  change Real.sqrt (Nat.factorial 1 : ℝ) *
    ‖gradeOneCoordinate (globalPhysicalSite N hN p.1.1 i,p.1.2)‖ ≤ 1
  rw [gradeOneCoordinate_norm]
  norm_num

set_option maxHeartbeats 1000000 in

 
theorem exists_globalGaussianPrefix_coherence
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (hGrow : Tendsto N (U : Filter ℕ) atTop)
    (hd : ∀ r i w, d r < siteModeDegree w → c r i w = 0)
    (R : ℕ → ℝ) (hR0 : ∀ r, 0 ≤ R r)
    (hR : ∀ r i, (∑ w, (c r i w)^2) ≤ (R r)^2) :
    ∃ (F : ∀ m, ℕ → PrimitiveFiniteForm U (LocalComplementSpace N m))
      (ν : ProbabilityMeasure (ℕ → ℝ))
      (Z : ℕ → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)),
      let b (m : ℕ) := fun a => physicalPadForm N U m (F m a)
      GlobalPhysicalMarginals N hN U (fun _ => ℕ) (fun m => catalogueDegrees U (FullRoleSpace N) (b m))
        (fun m => catalogueFamilies U (FullRoleSpace N) (b m)) ν ∧
      (∀ r, Z r ∈ Set.range (wickRestrictLp (globalJointCoords (globalJointTestDecode r))
        (ν : Measure (ℕ → ℝ)))) ∧
      (∀ r p, globalJointTestDecode r = .inr p → (Z r : (ℕ → ℝ) → ℝ) =ᵐ[(ν : Measure (ℕ → ℝ))]
        (fun x => x (globalPhysicalRawNum p))) ∧
      (∀ m r j, (fun x => prefixCoherenceRelation m
        (lpVectorRead (ν : Measure (ℕ → ℝ)) (fun a => Z (prefixCoherenceCode m r j a)) x))
          =ᵐ[(ν : Measure (ℕ → ℝ))] 0) ∧
      ∀ (s : Finset ℕ) (γ : ℕ → ℝ) (t : ℝ),
        Tendsto (fun i => ∫ x, smoothPhase t ((∑ r ∈ s, γ r • prefixCoherencePhysical N hN c d r i) x)
          ∂std (FullAtomSpace N i)) (U : Filter ℕ)
          (𝓝 (∫ x, smoothPhase t ((∑ r ∈ s, γ r • Z r) x) ∂(ν : Measure (ℕ → ℝ)))) := by
  classical
  let c' (r : ℕ) := c (Nat.unpair r).1
  let d' (r : ℕ) := d (Nat.unpair r).1
  let R' (r : ℕ) := R (Nat.unpair r).1
  let X := physicalComplementSliceL2 N c' physicalPrefixCoeffHead d'
  obtain ⟨F,ν,Z,hν,hS,hRaw,hW⟩ := globalComplement_jointRawPhase_limit N hN U X hU
    (physicalComplementSliceL2_graded N c' physicalPrefixCoeffHead d') (fun _ r => R' r)
    (fun m r i => physicalComplementSliceL2_bound N c' physicalPrefixCoeffHead d' R'
      (fun r => hR0 _) (fun r i => hR _ i) m r i) globalJointTestDecode
  refine ⟨F,ν,Z,hν,hS,hRaw,?_,hW⟩
  intro m r j
  let νi (i : ℕ) : ProbabilityMeasure (FullAtomSpace N i → ℝ) := ⟨std _,by unfold std; infer_instance⟩
  let f (i z : ℕ) := prefixCoherencePhysical N hN c d z i
  let E (z : ℕ) := match globalJointTestDecode z with | .inl p => R' p.2.1 | .inr _ => 1
  have hE (i z : ℕ) : ‖f i z‖ ≤ E z := by
    unfold f prefixCoherencePhysical E
    cases globalJointTestDecode z with
    | inl p =>
      change ‖complementPhysicalRole N X p.1 p.2.1 p.2.2 i‖ ≤ R' p.2.1
      unfold complementPhysicalRole
      rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
      exact physicalComplementSliceL2_bound N c' physicalPrefixCoeffHead d' R'
        (fun r => hR0 _) (fun r i => hR _ i) _ _ _
    | inr p => exact globalPhysicalRawRoleL2_bound N hN p i
  apply countableVector_relation_ae (U : Filter ℕ) νi ν f Z (prefixCoherenceCode m r j) E hE
    (fun s γ => hW s γ 1) (prefixCoherenceRelation m) (continuous_prefixCoherenceRelation m)
  filter_upwards [(tendsto_atTop.1 hGrow) m] with i hi
  exact prefixCoherencePhysical_ae N hN c d m r j i hi hd

end Green17.PhaseHaar
end
