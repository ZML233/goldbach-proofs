import Mathlib

open MeasureTheory Set Filter Topology
open scoped Pointwise
set_option maxHeartbeats 1600000 in
theorem Conjectures.Bsd.ClosureSupRcDistribute : (by classical exact ∀ {L H : Type*} [CommGroup L] [TopologicalSpace L] [Group H] [TopologicalSpace H] [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] (i : L →* H) (ci : Continuous i) (ν : MeasureTheory.Measure L) [MeasureTheory.Measure.IsHaarMeasure ν] (μ : MeasureTheory.Measure H) [MeasureTheory.Measure.IsHaarMeasure μ] (dom : Set H) (q : H → L) (op : IsOpen dom) (cont : ContinuousOn q dom) (stable : ∀ t g, g ∈ dom → i t * g ∈ dom) (q_mul : ∀ t g, g ∈ dom → q (i t * g) = t * q g) (w : CompactlySupportedContinuousMap L ℂ) (ψ : CompactlySupportedContinuousMap H ℂ) (hs : tsupport ψ ⊆ dom), ∃ (D : CompactlySupportedContinuousMap L ℂ) (b : CompactlySupportedContinuousMap H ℂ), tsupport D ⊆ q '' tsupport ψ ∧ D 1 = (∫ g, b g ∂μ) ∧ (∀ g, b g = w (q g) * ψ (i (q g)⁻¹ * g)) ∧ (∀ p : L → ℂ, Continuous p → (∫ z, D z * p z ∂ν) = (∫ z, w z ∂ν) * ∫ g, ψ g * p (q g) ∂μ)) := by
  classical
  intro L H cL topL gh topH tgl t2l lcl scl ml bl tgh t2h lch sch mh bh i ci ν hn μ hm dom q op cont stable act w ψ hs
  let C := (i '' tsupport w) * tsupport ψ
  let Q := q '' tsupport ψ
  have hc : IsCompact C := (w.hasCompactSupport.image ci).mul ψ.hasCompactSupport
  have hq : IsCompact Q := ψ.hasCompactSupport.image_of_continuousOn (cont.mono hs)
  have sub : C ⊆ dom := by
    rintro g ⟨_,⟨t,_,rfl⟩,y,hy,rfl⟩
    exact stable _ _ (hs hy)
  have loc (t : L) (g : H) (hw : w t ≠ 0) (hp : ψ (i t⁻¹ * g) ≠ 0) : g ∈ C := by
    refine ⟨i t, ⟨t,subset_tsupport w hw,rfl⟩,i t⁻¹ * g,subset_tsupport ψ hp,?_⟩
    simp
  let F := fun (z : L) (g : H) => w (q g / z) * ψ (i (q g / z)⁻¹ * g)
  have fs (z : L) (g : H) (hf : F z g ≠ 0) : z ∈ Q ∧ g ∈ C := by
    have h1 := left_ne_zero_of_mul hf
    have h2 := right_ne_zero_of_mul hf
    have hg := loc _ _ h1 h2
    refine ⟨⟨_,subset_tsupport ψ h2,?_⟩,hg⟩
    rw [act _ _ (sub hg)]
    simp [div_eq_mul_inv,mul_assoc]
  have cf : Continuous (Function.uncurry F) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨z,g⟩
    by_cases e : g ∈ dom
    · have cq : ContinuousAt (fun p : L × H => q p.2) (z,g) :=
        (cont.continuousAt (op.mem_nhds e)).comp continuous_snd.continuousAt
      have cw := cq.div' (continuous_fst.continuousAt)
      exact (w.continuous.continuousAt.comp cw).mul
        (ψ.continuous.continuousAt.comp ((ci.continuousAt.comp cw.inv).mul continuous_snd.continuousAt))
    · have hg : g ∈ Cᶜ := fun h => e (sub h)
      apply (continuousAt_const (y:= (0:ℂ))).congr
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hc.isClosed.isOpen_compl.mem_nhds hg) (x:=(z,g))] with p hp
      exact (not_ne_iff.mp (fun h => hp (fs p.1 p.2 h).2)).symm
  let A := fun z => ∫ g, F z g ∂μ
  have ca : Continuous A :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support (μ:=μ) hc cf.continuousOn
      (fun z g _ hg => not_ne_iff.mp fun h => hg (fs z g h).2))
  have sa : tsupport A ⊆ Q := by
    apply closure_minimal _ hq.isClosed
    intro z hz
    by_contra hnz
    have e0 : F z = fun _ => 0 := funext fun g => not_ne_iff.mp fun h => hnz (fs z g h).1
    exact hz (by simp [A,e0])
  let D : CompactlySupportedContinuousMap L ℂ :=
    ⟨⟨A,ca⟩,hq.of_isClosed_subset (isClosed_tsupport _) sa⟩
  let b : CompactlySupportedContinuousMap H ℂ :=
    ⟨⟨F 1,cf.comp (Continuous.prodMk_right (1:L))⟩,
      HasCompactSupport.of_support_subset_isCompact (f:=F 1) hc (fun g h => (fs 1 g h).2)⟩
  refine ⟨D,b,sa,rfl,?_,?_⟩
  · intro g
    change F 1 g = _
    simp [F]
  intro p cp
  let J := fun g => ψ g * p (q g)
  have cj : Continuous J := by
    rw [continuous_iff_continuousAt]
    intro g
    by_cases h : g ∈ dom
    · exact ψ.continuous.continuousAt.mul (cp.continuousAt.comp (cont.continuousAt (op.mem_nhds h)))
    · have hg : g ∈ (tsupport ψ)ᶜ := fun e => h (hs e)
      apply (continuousAt_const (y:=(0:ℂ))).congr
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hg] with y hy
      have hy' : ψ y = 0 := not_ne_iff.mp (fun ne => hy (subset_tsupport ψ ne))
      simp [J,hy']
  let G := fun (t : L) (g : H) => w t * J (i t⁻¹ * g)
  have cg : Continuous (Function.uncurry G) :=
    (w.continuous.comp continuous_fst).mul
      (cj.comp ((ci.comp continuous_fst.inv).mul continuous_snd))
  have ig : Integrable (Function.uncurry G) (ν.prod μ) := by
    apply cg.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (w.hasCompactSupport.prod hc)
    rintro ⟨t,g⟩ hg
    change w t * (ψ (i t⁻¹ * g) * p (q (i t⁻¹ * g))) ≠ 0 at hg
    have hw := left_ne_zero_of_mul hg
    exact ⟨subset_tsupport w hw,loc t g hw (left_ne_zero_of_mul (right_ne_zero_of_mul hg))⟩
  have iff0 : Integrable (Function.uncurry (fun z g => F z g * p z)) (ν.prod μ) := by
    apply (cf.mul (cp.comp continuous_fst)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hq.prod hc)
    rintro ⟨z,g⟩ h
    exact fs z g (left_ne_zero_of_mul h)
  have changeVar (z : L) (g : H) : F z g * p z = G (q g / z) g := by
    by_cases e : F z g = 0
    · change F z g * p z = w _ * (ψ _ * p _)
      rw [←mul_assoc]
      change F z g * p z = F z g * _
      simp [e]
    have hg := sub (fs z g e).2
    have hq' : q (i (q g / z)⁻¹ * g) = z := by
      rw [act _ _ hg];simp [div_eq_mul_inv,mul_assoc]
    simp only [F,G,J,hq',mul_assoc]
  change (∫ z, (∫ g, F z g ∂μ) * p z ∂ν) = (∫ z, w z ∂ν) * ∫ g, J g ∂μ
  simp_rw [←integral_mul_const]
  rw [integral_integral_swap iff0]
  calc
    _ = ∫ g, ∫ t, G t g ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards with g
      simp_rw [changeVar]
      exact integral_div_left_eq_self (fun t => G t g) ν (q g)
    _ = ∫ t, ∫ g, G t g ∂μ ∂ν := (integral_integral_swap ig).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      dsimp only [G]
      rw [integral_const_mul,integral_mul_left_eq_self]
