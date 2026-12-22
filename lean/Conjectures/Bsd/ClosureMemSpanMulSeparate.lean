import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
private theorem coordsSeparate22 : (by classical exact ∀ {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W] [FiniteDimensional k W] (ℓ : ι → Module.Dual k W), (∀ w : W, (∀ i, ℓ i w = 0) → w = 0) → ∀ {s₀ : Set ι}, LinearIndepOn k ℓ s₀ → ∃ s : Set ι, s.Finite ∧ s₀ ⊆ s ∧ ∃ b : Module.Basis s k W, ∀ (w : W) (i : s), b.repr w i = ℓ i.val w) := by
  classical
  intro k W ι _ _ _ _ ℓ hsep s₀ h
  have ht : Submodule.span k (Set.range ℓ) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    obtain ⟨i,hi⟩ := not_forall.mp (mt (hsep z) hz)
    exact ⟨ℓ i, Set.mem_range_self i, hi⟩
  let s := h.extend (Set.subset_univ _)
  let v := fun i : s => ℓ i.val
  have hv : LinearIndependent k v := h.linearIndepOn_extend (Set.subset_univ _)
  have hs : Submodule.span k (Set.range v) = ⊤ := by
    have he : Set.range v = ℓ '' s := by
      ext g
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i,i.property,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,hi⟩,rfl⟩
    rw [he, h.span_image_extend_eq_span_image (Set.subset_univ _),Set.image_univ,ht]
  let B := Module.Basis.mk hv (le_of_eq hs.symm)
  haveI : Finite s := Module.Finite.finite_basis B
  refine ⟨s, Set.finite_coe_iff.mp inferInstance, h.subset_extend (Set.subset_univ _),
    B.dualBasis.map (Module.evalEquiv k W).symm, ?_⟩
  intro w i
  change B.dualBasis.repr (Module.evalEquiv k W w) i = _
  rw [Module.Basis.dualBasis_repr, Module.evalEquiv_apply, Module.Dual.eval_apply]
  exact congrArg (fun g : Module.Dual k W => g w) (Module.Basis.mk_apply hv (le_of_eq hs.symm) i)

theorem Conjectures.Bsd.ClosureMemSpanMulSeparate : (by classical exact ∀ {K X Y : Type*} [Field K] (V : Submodule K (X → K)) (W : Submodule K (Y → K)), Module.Finite K ↥V → ∀ (f : X × Y → K), (∀ y : Y, (fun x : X => f (x, y)) ∈ V) → (∀ x : X, (fun y : Y => f (x, y)) ∈ W) → f ∈ Submodule.span K {p : X × Y → K | ∃ s ∈ V, ∃ t ∈ W, p = fun z : X × Y => s z.1 * t z.2}) := by
  classical
  intro K X Y _ V W hV f hf hg
  let ℓ : X → Module.Dual K V := fun x =>
    { toFun := fun w => w.val x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsep (w : V) (h : ∀ x, ℓ x w = 0) : w = 0 := Subtype.ext (funext h)
  have hi : LinearIndepOn K ℓ ∅ := linearIndepOn_empty K ℓ
  obtain ⟨s,hs,_,b,hb⟩ := coordsSeparate22 ℓ hsep hi
  letI := hs.fintype
  let term := fun (i : s) (z : X × Y) => (b i).val z.1 * f (i.val, z.2)
  have e : f = ∑ i : s, term i := by
    funext z
    rw [Finset.sum_apply]
    let w : V := ⟨fun x => f (x,z.2), hf z.2⟩
    have h := congrArg (ℓ z.1) (b.sum_repr w).symm
    rw [map_sum] at h
    refine h.trans (Finset.sum_congr rfl ?_)
    intro i _
    rw [map_smul, hb, smul_eq_mul,mul_comm]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
    ⟨(b i).val, (b i).property, fun y => f (i.val, y), hg i.val, rfl⟩
