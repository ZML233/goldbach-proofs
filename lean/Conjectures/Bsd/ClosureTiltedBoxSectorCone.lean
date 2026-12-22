import Mathlib

theorem Conjectures.Bsd.ClosureTiltedBoxSectorCone : (by classical exact ∀ {ι : Type} [Fintype ι], let Mom := Option ι → ℝ; let Slope := ι → ℝ; let dir : Slope → Mom := fun x o => o.elim 1 x; ∀ (f : Mom →L[ℝ] ℝ) (c w : Mom), f c = 1 → (∀ i, 0 < w i) → w none < c none → ∃ S : Set Slope, (∃ cuts : Finset (Mom →L[ℝ] ℝ), ∀ x : Slope, x ∈ S ↔ ∀ a ∈ cuts, a (dir x) ≤ 0) ∧ IsCompact S ∧ (interior S).Nonempty ∧ (∀ p : Mom, (∃ r : ℝ, 0 ≤ r ∧ ∃ s ∈ S, p = r • dir s) ↔ (0 ≤ f p ∧ ∀ i, |p i - f p * c i| ≤ f p * w i))) := by
  classical
  intro ι fi Mom Slope dir f c w fc hw hwc
  have cp : 0 < c none := (hw none).trans hwc
  have cd : Continuous dir := by
    apply continuous_pi
    rintro (_|i)
    · exact continuous_const
    · exact continuous_apply i
  let P := fun p : Mom => 0 ≤ f p ∧ ∀ i, |p i - f p * c i| ≤ f p * w i
  let S : Set Slope := {x | P (dir x)}
  let a : Slope := fun i => (c none)⁻¹ * c (some i)
  have da : dir a = (c none)⁻¹ • c := by
    funext i
    cases i with
    | none => exact (inv_mul_cancel₀ cp.ne').symm
    | some i => rfl
  have fa : f (dir a) = (c none)⁻¹ := by rw [da,map_smul,fc,smul_eq_mul,mul_one]
  have ia : a ∈ interior S := by
    let U : Set Slope := {x | 0 < f (dir x)} ∩
      ⋂ i, {x | |dir x i - f (dir x) * c i| < f (dir x) * w i}
    have cf := f.continuous.comp cd
    have ou : IsOpen U := by
      apply IsOpen.inter
      · exact isOpen_lt continuous_const cf
      · apply isOpen_iInter_of_finite
        intro i
        exact isOpen_lt (((continuous_apply i).comp cd).sub (cf.mul continuous_const)).abs
          (cf.mul continuous_const)
    suffices us : U ⊆ S by
      apply interior_maximal us ou
      refine ⟨show 0 < f (dir a) by rw [fa]; positivity, Set.mem_iInter.mpr ?_⟩
      intro i
      change |dir a i - f (dir a) * c i| < f (dir a) * w i
      rw [fa,da,Pi.smul_apply,smul_eq_mul,sub_self,abs_zero]
      exact mul_pos (inv_pos.mpr cp) (hw i)
    · intro x hx
      exact ⟨le_of_lt hx.1,fun i => le_of_lt (Set.mem_iInter.mp hx.2 i)⟩
  refine ⟨S, ?_, ?_, ⟨a,ia⟩, ?_⟩
  · let g : Option ι → Mom →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i - c i • f
    let l := fun i => g i - w i • f
    let r := fun i => -g i - w i • f
    refine ⟨insert (-f) ((Finset.univ.image l) ∪ (Finset.univ.image r)), ?_⟩
    intro x
    change P (dir x) ↔ _
    simp only [Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image, Finset.mem_univ, forall_true_left]
    change _ ↔ -f (dir x) ≤ 0 ∧ (∀ i, dir x i - c i * f (dir x) - w i * f (dir x) ≤ 0) ∧ (∀ i, -(dir x i - c i * f (dir x)) - w i * f (dir x) ≤ 0)
    constructor
    · rintro ⟨h,hb⟩
      refine ⟨neg_nonpos.mpr h, fun i => ?_, fun i => ?_⟩
      · linarith only [(abs_le.mp (hb i)).2]
      · linarith only [(abs_le.mp (hb i)).1]
    · rintro ⟨h,hl,hr⟩
      refine ⟨neg_nonpos.mp h, fun i => abs_le.mpr ⟨?_,?_⟩⟩
      · linarith only [hr i]
      · linarith only [hl i]
  · have cf := f.continuous.comp cd
    have cl : IsClosed S := by
      change IsClosed ({x | 0 ≤ f (dir x)} ∩ {x | ∀ i, |dir x i - f (dir x) * c i| ≤ f (dir x) * w i})
      rw [Set.setOf_forall]
      apply IsClosed.inter (isClosed_le continuous_const cf)
      apply isClosed_iInter
      intro i
      exact isClosed_le (((continuous_apply i).comp cd).sub (cf.mul continuous_const)).abs
        (cf.mul continuous_const)
    let b : Slope := fun i => (c none - w none)⁻¹ * (|c (some i)| + w (some i))
    apply isCompact_Icc.of_isClosed_subset cl (s := Set.Icc (-b) b)
    intro x hx
    change P (dir x) at hx
    have h0 := (abs_le.mp (hx.2 none)).1
    change -(f (dir x) * w none) ≤ 1 - f (dir x) * c none at h0
    have hu : f (dir x) ≤ (c none - w none)⁻¹ := by
      rw [← one_div,le_div_iff₀ (sub_pos.mpr hwc)]
      linarith
    have bound (i : ι) : |x i| ≤ b i := by
      calc
        _ ≤ |x i - f (dir x) * c (some i)| + |f (dir x) * c (some i)| := by simpa using abs_add_le (x i - f (dir x) * c (some i)) (f (dir x) * c (some i))
        _ ≤ f (dir x) * w (some i) + |f (dir x) * c (some i)| := add_le_add_left (hx.2 (some i)) _
        _ = f (dir x) * (|c (some i)| + w (some i)) := by rw [abs_mul,abs_of_nonneg hx.1];ring
        _ ≤ b i := mul_le_mul_of_nonneg_right hu (add_nonneg (abs_nonneg _) (hw _).le)
    exact ⟨fun i => (abs_le.mp (bound i)).1,fun i => (abs_le.mp (bound i)).2⟩
  · intro p
    have scale (t : ℝ) (ht : 0 ≤ t) (v : Mom) (hv : P v) : P (t • v) := by
      unfold P
      rw [map_smul,smul_eq_mul]
      refine ⟨mul_nonneg ht hv.1,fun i => ?_⟩
      rw [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sub,abs_mul,abs_of_nonneg ht,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hv.2 i) ht
    constructor
    · rintro ⟨t,ht,x,hx,rfl⟩
      exact scale t ht _ hx
    · intro hp
      change P p at hp
      rcases hp.1.eq_or_lt with h|h
      · refine ⟨0,le_rfl,a,interior_subset ia,?_⟩
        rw [zero_smul]
        funext i
        have hi := hp.2 i
        change p i = 0
        simpa [← h] using hi
      · have h0 := (abs_le.mp (hp.2 none)).1
        have hp0 : 0 < p none := by nlinarith [mul_pos h (sub_pos.mpr hwc)]
        let x : Slope := fun i => (p none)⁻¹ * p (some i)
        have dx : dir x = (p none)⁻¹ • p := by
          funext i
          cases i with
          | none => exact (inv_mul_cancel₀ hp0.ne').symm
          | some i => rfl
        refine ⟨p none,hp0.le,x,?_,?_⟩
        · change P (dir x)
          rw [dx]
          exact scale _ (inv_pos.mpr hp0).le _ hp
        · rw [dx,smul_inv_smul₀ hp0.ne']
