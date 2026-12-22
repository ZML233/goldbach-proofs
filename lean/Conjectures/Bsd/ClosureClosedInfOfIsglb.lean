import Mathlib

theorem Conjectures.Bsd.ClosureClosedInfOfIsglb : (by classical exact ∀ {L : Type*} [SemilatticeInf L] [TopologicalSpace L] [InfConvergenceClass L] {P : L → Prop}, IsClosed {x : L | P x} → (∀ x y : L, P x → P y → P (x ⊓ y)) → ∀ {s : Set L}, Set.Nonempty s → (∀ x ∈ s, P x) → ∀ {a : L}, IsGLB s a → P a) := by
  classical
  intro L _ _ _ P hc hi s hs hPs a ha
  let t : Set L := {x : L | P x ∧ a ≤ x}
  have hst : s ⊆ t := fun x hx => ⟨hPs x hx, ha.1 hx⟩
  have hta : IsGLB t a := ⟨fun _ hx => hx.2, fun _ hy => ha.2 (fun _ hx => hy (hst hx))⟩
  have htne : t.Nonempty := hs.mono hst
  have : Nonempty t := htne.to_subtype
  have : IsCodirectedOrder t := ⟨fun x y =>
    ⟨⟨x.val ⊓ y.val, hi x.val y.val x.property.1 y.property.1, le_inf x.property.2 y.property.2⟩,
      inf_le_left, inf_le_right⟩⟩
  have htend : Filter.Tendsto (Subtype.val : t → L) Filter.atBot (nhds a) :=
    InfConvergenceClass.tendsto_coe_atBot_isGLB a t hta
  exact hc.mem_of_tendsto htend (Filter.Eventually.of_forall fun x => x.property.1)
